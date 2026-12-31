"""Copy small helpers of SymPy that only use Python, for the interpreter to run.

Run with the oracle Python (see gen_core_tables.py):

    python oracle/gen_tables_sources.py

Writes crates/rsympy-core/src/parsing/pyrun/generated_sources.py. What SymPy's
own functions need of these is written in Rust (a word is reduced by
`combinatorics/rewriting.rs`, not by `RewritingSystem`); this is for the code
that asks for the helper itself. After a line `#: sympy.core.containers` come
the names that the helpers of this module take from elsewhere, and the helpers
without their docstrings and annotations.
"""

import __future__
import ast
import builtins
import importlib
import importlib.util
import inspect
import pathlib
import types

OUT = pathlib.Path(__file__).resolve().parent.parent / "crates/rsympy-core/src/parsing/pyrun/generated_sources.py"

# (`module#packages`: functions that are written in Rust for SymPy's objects,
# as they are for those of numpy and scipy; `module#rest`: functions that are
# written in Rust for what they are meant for, and run from here for what the
# Rust version says it cannot do, above all wrong arguments and their errors)
HELPERS = {
    "sympy.assumptions.ask": "AssumptionKeys",
    "sympy.assumptions.assume": "assuming",
    "sympy.assumptions.handlers.common": "AskHandler CommonHandler ask_all ask_any",
    "sympy.assumptions.handlers.matrices": "BM_elements MS_elements",
    "sympy.assumptions.lra_satask":
        "WHITE_LIST _pred_to_binrel _preprocess check_satisfiability get_all_pred_and_expr_from_enc_cnf "
        "pred_to_pos_neg_zero",
    "sympy.assumptions.satask": "check_satisfiability",
    "sympy.assumptions.wrapper": "make_eval_method",
    "sympy.combinatorics.fp_groups": "descendant_subgroups first_in_class try_descendant vfp_group xfp_group",
    "sympy.combinatorics.rewritingsystem": "RewritingSystem",
    "sympy.combinatorics.rewritingsystem_fsm": "State StateMachine",
    "sympy.codegen.ast#rest": "aug_assign",
    "sympy.core.assumptions": "StdFactKB _assume_rules as_property make_property",
    "sympy.core.containers": "OrderedSet",
    "sympy.core.coreerrors": "LazyExceptionMessage",
    "sympy.core.evalf": "evalf_symbol",
    "sympy.core.expr": "ExprBuilder",
    "sympy.core.facts": "FactKB Prover TautologyDetected",
    "sympy.core.kind": "KindDispatcher",
    "sympy.core.mul": "NC_Marker",
    "sympy.core.multidimensional": "apply_on_element",
    "sympy.core.parameters": "distribute",
    "sympy.crypto.crypto#rest":
        "AZ padded_key check_and_join _prep cycle_list encipher_shift decipher_shift encipher_rot13 "
        "decipher_rot13 encipher_affine decipher_affine encipher_atbash decipher_atbash encipher_substitution "
        "encipher_vigenere decipher_vigenere encipher_hill decipher_hill encipher_bifid decipher_bifid "
        "bifid_square encipher_bifid5 decipher_bifid5 bifid5_square encipher_bifid6 decipher_bifid6 bifid6_square "
        "_decipher_rsa_crt _rsa_key rsa_public_key rsa_private_key _encipher_decipher_rsa encipher_rsa "
        "decipher_rsa kid_rsa_public_key kid_rsa_private_key encipher_kid_rsa decipher_kid_rsa encode_morse "
        "decode_morse lfsr_sequence lfsr_autocorrelation lfsr_connection_polynomial elgamal_private_key "
        "elgamal_public_key encipher_elgamal decipher_elgamal dh_private_key dh_public_key dh_shared_key "
        "_legendre _random_coprime_stream gm_private_key gm_public_key encipher_gm decipher_gm encipher_railfence "
        "decipher_railfence bg_private_key bg_public_key encipher_bg decipher_bg",
    "sympy.diffgeom.diffgeom": "dummyfy",
    "sympy.external.importtools": "_component_re version_tuple",
    "sympy.holonomic.holonomic": "DMFdiff DMFsubs",
    "sympy.integrals.heurisch": "BesselTable DiffCache",
    "sympy.integrals.intpoly": "plot_polynomial plot_polytope",
    "sympy.integrals.laplace": "DEBUG_WRAP",
    "sympy.integrals.manualintegrate": "multiplexer proxy_rewriter rewriter trig_rewriter uncurry",
    "sympy.interactive.traversal": "interactive_traversal",
    "sympy.logic.algorithms.lra_theory":
        "ALLOWED_PRED Boundary HANDLE_NEGATION LRAVariable _eval_binrel _list_terms "
        "_sep_const_coeff _sep_const_terms",
    "sympy.logic.algorithms.dpll#rest":
        "dpll_int_repr find_pure_symbol_int_repr find_unit_clause_int_repr pl_true_int_repr unit_propagate_int_repr",
    "sympy.logic.boolalg#rest":
        "ANFform POSform SOPform _check_pair _convert_to_varsPOS _convert_to_varsSOP _input_to_binlist "
        "_rem_redundancy _simplified_pairs _sop_form anf_coeffs bool_maxterm bool_minterm bool_monomial "
        "gateinputcount truth_table",
    "sympy.logic.inference#rest": "pl_true",
    "sympy.logic.utilities.dimacs": "load_file",
    "sympy.matrices.dense": "list2numpy matrix2numpy symarray",
    "sympy.matrices.expressions.matexpr": "get_postprocessor",
    "sympy.matrices.expressions.slice": "mat_slice_of_slice normalize slice_of_slice",
    "sympy.matrices.immutable": "sympify_mpmath_matrix",
    "sympy.matrices.utilities": "DotProdSimpState _get_intermediate_simp _get_intermediate_simp_bool",
    "sympy.multipledispatch.conflict": "edge",
    "sympy.multipledispatch.core": "ismethod",
    "sympy.multipledispatch.dispatcher": "source warning_text",
    "sympy.ntheory.factor_": "FactorCache",
    "sympy.parsing.c.c_parser": "CCodeConverter",
    "sympy.parsing.fortran.fortran_parser": "ASR2PyVisitor",
    "sympy.parsing.sympy_parser": "AppliedFunction ParenthesisGroup",
    "sympy.physics.quantum.identitysearch": "random_identity_search",
    "sympy.physics.quantum.matrixutils":
        "numpy_to_sympy scipy_sparse_to_sympy sympy_to_numpy sympy_to_scipy_sparse to_numpy to_scipy_sparse",
    "sympy.physics.quantum.density#packages": "entropy",
    "sympy.physics.quantum.identitysearch#packages": "is_scalar_sparse_matrix",
    "sympy.physics.quantum.matrixutils#packages":
        "_numpy_eye _numpy_matrix_to_zero _numpy_tensor_product _numpy_zeros _scipy_sparse_eye "
        "_scipy_sparse_matrix_to_zero _scipy_sparse_tensor_product _scipy_sparse_zeros flatten_scalar "
        "matrix_dagger matrix_eye matrix_tensor_product matrix_to_zero matrix_zeros to_sympy",
    "sympy.physics.quantum.represent#packages": "_sympy_to_scalar represent",
    "sympy.physics.quantum.qasm": "read_qasm_file",
    "sympy.physics.quantum.shor": "period_find shor",
    "sympy.physics.secondquant": "KeyPrinter",
    "sympy.plotting.plot#rest": "check_arguments",
    "sympy.plotting.utils#rest": "_check_arguments _create_ranges",
    "sympy.plotting.series": "IntervalMathPrinter _adaptive_eval flat",
    "sympy.polys.compatibility": "IPolys",
    "sympy.polys.densebasic": "dmp_slice dmp_slice_in",
    "sympy.polys.domains.groundtypes": "_GMPYInteger _GMPYRational",
    "sympy.polys.domains.realfield": "to_rational",
    "sympy.polys.euclidtools": "_collins_crt",
    "sympy.polys.factortools": "dmp_gf_factor dmp_zz_wang_lead_coeffs dmp_zz_wang_test_points",
    "sympy.polys.groebnertools": "cp_cmp lbp_cmp sig_key",
    "sympy.polys.matrices.linsolve": "sympy_dict_to_dm",
    "sympy.polys.matrices.normalforms": "add_columns",
    "sympy.polys.matrices.sdm":
        "binop_dict sdm_dotvec sdm_matmul sdm_matmul_exraw sdm_matvecmul sdm_nullspace_from_rref "
        "sdm_particular_from_rref sdm_transpose unop_dict",
    "sympy.polys.monomials": "monomial_pow term_div",
    "sympy.polys.numberfields.galois_resolvents":
        "Resolvent define_resolvents generate_lambda_lookup s_vars sparse_symmetrize_resolvent_coeffs wrap",
    "sympy.polys.numberfields.galoisgroups": "has_square_disc",
    "sympy.polys.partfrac": "apart_full_decomposition apart_list_full_decomposition",
    "sympy.polys.polyclasses": "init_normal_ANP init_normal_DMF",
    "sympy.polys.polyquinticconst": "PolyQuintic",
    "sympy.polys.polytools": "named_poly",
    "sympy.polys.polyutils": "expr_from_dict",
    "sympy.polys.ring_series": "_rs_series rs_min_pow rs_puiseux2",
    "sympy.polys.rootisolation": "_mobius_from_interval dup_outer_refine_real_root",
    "sympy.polys.solvers": "RawMatrix",
    "sympy.polys.sqfreetools": "_dup_check_degrees dmp_gf_sqf_list dmp_gf_sqf_part dup_gf_sqf_list dup_gf_sqf_part",
    "sympy.polys.subresultants_qq_zz": "correct_sign create_ma final_touches find_degree row2poly",
    "sympy.printing.codeprinter": "requires",
    "sympy.printing.pretty.pretty_symbology": "U",
    "sympy.printing.printer": "_PrintFunction print_function printer_context",
    "sympy.series.fourier": "fourier_cos_seq fourier_sin_seq",
    "sympy.series.gruntz": "SubsSet build_expression_tree mrv_max1 mrv_max3",
    "sympy.sets.sets": "is_function_invertible_in_set",
    "sympy.simplify.cse_main": "FuncArgTracker",
    "sympy.simplify.hyperexpand": "MeijerFormula add_formulae add_meijerg_formulae debug make_simp",
    "sympy.solvers.ode.ode":
        "_nonlinear_2eq_order1_type1 _nonlinear_2eq_order1_type2 _nonlinear_2eq_order1_type3 "
        "_nonlinear_2eq_order1_type4 _nonlinear_2eq_order1_type5 _nonlinear_3eq_order1_type1 "
        "_nonlinear_3eq_order1_type2 _nonlinear_3eq_order1_type3 _nonlinear_3eq_order1_type4 "
        "_nonlinear_3eq_order1_type5 check_linear_2eq_order1 check_nonlinear_2eq_order1 check_nonlinear_3eq_order1 "
        "sysode_linear_2eq_order1 sysode_nonlinear_2eq_order1 sysode_nonlinear_3eq_order1",
    "sympy.solvers.ode.riccati": "compute_m_ybar",
    "sympy.stats.joint_rv": "SampleJointNumpy SampleJointPymc SampleJointScipy _get_sample_class_jrv",
    "sympy.stats.matrix_distributions":
        "SampleMatrixNumpy SampleMatrixPymc SampleMatrixScipy _get_sample_class_matrixrv",
    "sympy.stats.rv":
        "sample sample_iter sample_iter_lambdify sample_iter_subs sampling_E sampling_P sampling_density",
    "sympy.stats.sampling.sample_numpy": "do_sample_numpy",
    "sympy.stats.sampling.sample_pymc": "do_sample_pymc",
    "sympy.stats.sampling.sample_scipy": "do_sample_scipy",
    "sympy.tensor.tensor": "get_postprocessor",
    "sympy.utilities.decorator": "doctest_depends_on",
    "sympy.utilities.iterables": "interactive_traversal",
    "sympy.utilities.iterables#rest": "_partition reshape take",
    "sympy.utilities.magic": "pollute",
    "sympy.utilities.misc#rest": "replace translate",
    "sympy.utilities.matchpy_connector": "ReplacementInfo Wildcard",
    "sympy.vector.vector": "get_postprocessor",
}

# Methods of classes that are written in Rust: small ones that nothing else
# asks for, and those of a base class that every object has another version of
# (`GeometryEntity.is_similar(Point(0, 0), x)`). `GeometryEntity.is_similar`
# becomes the function `GeometryEntity__is_similar`, a class method `C.m`
# `C__cls__m` and a static one `C__static__m`.
PARTS = {
    "sympy.assumptions.assume":
        "Predicate.register_many UndefinedPredicate.add_handler UndefinedPredicate.remove_handler",
    "sympy.assumptions.cnf": "CNF.add_clauses EncodedCNF.copy EncodedCNF.encode EncodedCNF.encode_arg",
    "sympy.combinatorics.coset_table":
        "CosetTable.merge CosetTable.modified_merge CosetTable.process_deductions "
        "CosetTable.process_deductions_check",
    "sympy.core.logic": "AndOr_Base.flatten",
    "sympy.core.operations": "AssocOp.flatten",
    "sympy.diffgeom.diffgeom":
        "CoordSystem._fill_gaps_in_transformations CoordSystem._inv_transf CoordSystem.connect_to",
    "sympy.functions.elementary.trigonometric":
        "ReciprocalTrigonometricFunction._calculate_reciprocal ReciprocalTrigonometricFunction._call_reciprocal "
        "ReciprocalTrigonometricFunction.fdiff",
    "sympy.geometry.entity":
        "GeometryEntity.ambient_dimension GeometryEntity.bounds GeometryEntity.intersection "
        "GeometryEntity.is_similar",
    "sympy.geometry.line": "LinearEntity.contains",
    "sympy.holonomic.holonomicerrors": "BaseHolonomicError.new",
    "sympy.integrals.risch": "DifferentialExtension.reset",
    "sympy.matrices.common": "MatrixArithmetic.multiply MatrixArithmetic.rmultiply MatrixOperations.simplify",
    "sympy.matrices.matrixbase": "MatrixBase.key2bounds",
    "sympy.multipledispatch.dispatcher":
        "Dispatcher.dispatch_iter Dispatcher.get_func_annotations Dispatcher.get_func_params Dispatcher.help "
        "MethodDispatcher.get_func_params",
    "sympy.ntheory.factor_": "FactorCache.get_external",
    "sympy.physics.biomechanics.activation":
        "ActivationBase.F ActivationBase.M ActivationBase.constants ActivationBase.input_vars ActivationBase.order "
        "ActivationBase.p ActivationBase.r ActivationBase.rhs ActivationBase.state_vars ActivationBase.x",
    "sympy.plotting.series":
        "LineOver1DRangeSeries._adaptive_sampling_helper Parametric2DLineSeries._adaptive_sampling_helper "
        "ImplicitSeries._adaptive_eval ImplicitSeries._get_raster_interval Line2DBaseSeries.get_segments "
        "Line2DBaseSeries.get_color_array SurfaceBaseSeries.get_color_array",
    "sympy.polys.agca.ideals": "Ideal.reduce_element",
    "sympy.polys.agca.modules": "Module.convert",
    "sympy.polys.domains.expressionrawdomain": "ExpressionRawDomain.new",
    "sympy.polys.domains.fractionfield": "FractionField.factorial",
    "sympy.polys.domains.gaussiandomains": "GaussianIntegerRing.normalize",
    "sympy.polys.domains.gmpyintegerring":
        "GMPYIntegerRing.from_RealField GMPYIntegerRing.from_ZZ_python GMPYIntegerRing.from_sympy",
    "sympy.polys.domains.gmpyrationalfield":
        "GMPYRationalField.factorial GMPYRationalField.from_GaussianRationalField GMPYRationalField.from_ZZ_gmpy "
        "GMPYRationalField.from_ZZ_python GMPYRationalField.rem",
    "sympy.polys.domains.old_fractionfield":
        "FractionField.factorial FractionField.from_QQ_gmpy FractionField.from_QQ_python "
        "FractionField.from_RealField FractionField.from_ZZ FractionField.from_ZZ_gmpy "
        "FractionField.from_ZZ_python",
    "sympy.polys.domains.old_polynomialring":
        "PolynomialRingBase.factorial PolynomialRingBase.from_AlgebraicField "
        "PolynomialRingBase.from_PolynomialRing PolynomialRingBase.from_QQ PolynomialRingBase.from_QQ_gmpy "
        "PolynomialRingBase.from_QQ_python PolynomialRingBase.from_RealField PolynomialRingBase.from_ZZ "
        "PolynomialRingBase.from_ZZ_gmpy PolynomialRingBase.from_ZZ_python",
    "sympy.polys.domains.realfield": "RealField.to_rational",
    "sympy.polys.fields": "FracElement.compose",
    "sympy.polys.matrices.ddm": "DDM.flatiter",
    "sympy.polys.monomials": "Monomial.rebuild",
    "sympy.polys.polyclasses": "DMF.frac_unify DMF.poly_unify DMP.from_monoms_coeffs",
    "sympy.polys.polyerrors": "BasePolynomialError.new",
    "sympy.polys.rings": "PolyElement.new PolyElement.str",
    "sympy.series.sequences": "SeqAdd.reduce SeqFormula._add SeqFormula._mul SeqMul.reduce SeqPer._add SeqPer._mul",
    "sympy.sets.sets": "Interval.to_mpi",
    "sympy.simplify.hyperexpand": "MeijerFormulaCollection.lookup_origin",
    "sympy.solvers.ode.single":
        "AlmostLinear._wilds Bernoulli._wilds FirstExact._wilds FirstLinear._wilds "
        "HomogeneousCoeffSubsDepDivIndep._wilds HomogeneousCoeffSubsIndepDivDep._wilds LinearCoefficients._wilds "
        "Liouville._wilds RationalRiccati._wilds RiccatiSpecial._wilds SecondNonlinearAutonomousConserved._wilds "
        "Separable._wilds SingleODEProblem.iter_numbered_constants SinglePatternODESolver.wilds "
        "SinglePatternODESolver.wilds_match",
    "sympy.stats.compound_rv": "CompoundPSpace.set CompoundPSpace.symbol",
    "sympy.stats.crv":
        "SingleContinuousPSpace.sample "
        "ContinuousPSpace.compute_cdf ContinuousPSpace.compute_characteristic_function "
        "ContinuousPSpace.compute_density ContinuousPSpace.compute_moment_generating_function "
        "ContinuousPSpace.compute_quantile",
    "sympy.stats.drv": "DiscretePSpace.eval_prob SingleDiscretePSpace.sample",
    "sympy.stats.frv":
        "FinitePSpace.prob_of FinitePSpace.sample SingleFiniteDistribution.items SingleFinitePSpace._density",
    "sympy.stats.joint_rv":
        "JointDistribution.domain JointDistribution.sample JointPSpace.sample MarginalDistribution.compute_pdf",
    "sympy.stats.joint_rv_types": "GeneralizedMultivariateLogGammaDistribution.check",
    "sympy.stats.matrix_distributions": "MatrixDistribution.sample MatrixPSpace.sample",
    "sympy.stats.random_matrix_models": "RandomMatrixEnsembleModel.density",
    "sympy.stats.rv": "ConditionalDomain.as_boolean Distribution.sample IndependentProductPSpace.sample PSpace.sample",
    "sympy.stats.stochastic_process": "StochasticPSpace.compute_expectation",
    "sympy.stats.stochastic_process_types":
        "MarkovProcess.replace_with_index StochasticProcess.sample StochasticStateSpaceOf.process",
    "sympy.tensor.array.expressions.array_expressions": "ArrayContraction.free_indices",
    "sympy.tensor.tensor": "TensorIndexType.set_metric",
    "sympy.utilities.codegen": "CodeGenArgumentListError.missing_args",
    "sympy.vector.orienters": "ThreeAngleOrienter.rot_order",
}

# The only methods taken from a large class.
METHODS = {"IPolys": lambda name: name.startswith("gf_") or name in (
    "to_gf_dense", "from_gf_dense", "dmp_gf_factor", "dup_gf_factor", "dup_inner_gcd", "dup_inner_subresultants", "dmp_gf_sqf_list", "dmp_gf_sqf_part", "dup_zz_zassenhaus",
    "dup_gf_sqf_list", "dup_gf_sqf_part", "dup_inner_isolate_negative_roots", "dup_inner_isolate_positive_roots",
    "dup_inner_isolate_real_roots", "dup_inner_refine_real_root", "dup_outer_refine_real_root",
    "dup_step_refine_real_root")}


class Bare(ast.NodeTransformer):
    """Takes out docstrings and annotations, for a module of the package."""

    def __init__(self, package):
        self.package = package

    def body(self, node):
        self.generic_visit(node)
        # (`public` only adds to `__all__`)
        node.decorator_list = [d for d in node.decorator_list if ast.unparse(d) != "public"]
        if ast.get_docstring(node) is not None:
            node.body = node.body[1:] or [ast.Pass()]
        return node

    def visit_ClassDef(self, node):
        if keep := METHODS.get(node.name):
            node.decorator_list = []
            node.body = [n for n in node.body if isinstance(n, ast.FunctionDef) and keep(n.name)]
        # (`list[TOKEN]`)
        node.bases = [b.value if isinstance(b, ast.Subscript) else b for b in node.bases]
        if any(ast.unparse(b) == "NamedTuple" for b in node.bases):
            fields = " ".join(n.target.id for n in node.body if isinstance(n, ast.AnnAssign))
            return ast.parse(f"{node.name} = namedtuple({node.name!r}, {fields!r})").body[0]
        return self.body(node)

    def visit_FunctionDef(self, node):
        node.returns = None
        return self.body(node)

    def visit_ImportFrom(self, node):
        if node.level:
            name = "." * node.level + (node.module or "")
            node.module, node.level = importlib.util.resolve_name(name, self.package), 0
        return node

    def visit_arg(self, node):
        node.annotation = None
        return node

    def visit_AnnAssign(self, node):
        return ast.Assign([node.target], node.value) if node.value else None


def package(tree, name):
    """The statement that gives a module what `name` is, for a package that may
    not be there."""
    if name == "sparse":
        return "sparse = scipy.sparse if scipy else None"
    for n in tree.body:
        if isinstance(n, ast.Assign) and ast.unparse(n.targets[0]) == name \
                and isinstance(n.value, ast.Call) and ast.unparse(n.value.func) == "import_module":
            return ast.unparse(n)
    return None


def imported(module, name):
    """The line that gives `name` in the module."""
    o = vars(module)[name]
    if isinstance(o, types.ModuleType):
        return f"import {o.__name__} as {name}"
    home = getattr(o, "__module__", None) or ""
    home = {"_io": "io", "pathlib._local": "pathlib"}.get(home, home)
    if home.startswith("mpmath."):
        home = "mpmath" if hasattr(importlib.import_module("mpmath"), o.__name__) else "mpmath.libmp"
    if isinstance(o, (type, types.FunctionType)) and home != module.__name__ and "." not in o.__qualname__ \
            and getattr(importlib.import_module(home), o.__name__, None) is o:
        return f"from {home} import {o.__name__} as {name}"
    # (a table that another of these modules has)
    for path, names in HELPERS.items():
        if name in names.split() and isinstance(o, (dict, set)) \
                and getattr(importlib.import_module(path), name, None) is o:
            return f"from {path} import {name}"
    return f"from {module.__name__} import {name}"


def base_method(tree, name):
    owner, name = name.split(".")
    c = next(n for n in tree.body if getattr(n, "name", None) == owner)
    for n in c.body:
        if getattr(n, "name", None) == name:
            kind = {"classmethod": "cls__", "staticmethod": "static__"}
            kind = "".join(kind.get(ast.unparse(d), "") for d in n.decorator_list)
            n.name, n.decorator_list = f"{owner}__{kind}{name}", []
            return n
        # (`process = property(lambda self: self.args[0])`)
        if isinstance(n, ast.Assign) and ast.unparse(n.targets[0]) == name:
            get = n.value.args[0]
            f = ast.parse(f"def {owner}__{name}(): pass").body[0]
            f.args, f.body = get.args, [ast.Return(get.body)]
            return f
    raise ValueError(name)


def section(path, names, methods):
    module = importlib.import_module(path.split("#")[0])
    tree = ast.parse(inspect.getsource(module))
    bare = Bare(module.__package__)
    # (`else:` of what is not installed)
    body = [n for part in tree.body for n in [part, *getattr(part, "orelse", [])]]
    found = [bare.visit(n) for n in body
             if getattr(n, "name", None) in names or isinstance(n, ast.Assign) and ast.unparse(n.targets[0]) in names]
    assert len(found) == len(names), (path, names)
    # (`@do_sample_numpy.register(BetaDistribution)`)
    found += [bare.visit(n) for n in tree.body if isinstance(n, ast.FunctionDef) for d in n.decorator_list
              if ast.unparse(d).split(".register(")[0] in names]
    found += [bare.visit(base_method(tree, m)) for m in methods]
    used = {n.id for f in found for n in ast.walk(f) if isinstance(n, ast.Name)}
    if "sparse" in used:
        used.add("scipy")
    packages = {n: package(tree, n) for n in sorted(used - set(names))}
    lines = [imported(module, n) for n, p in packages.items() if n in vars(module) and not hasattr(builtins, n)
             and n not in __future__.all_feature_names and not p]
    if any(packages.values()):
        lines.append("from sympy.external import import_module")
        lines += [p for p in packages.values() if p]
    if "namedtuple" in used and "namedtuple" not in vars(module):
        lines.append("from collections import namedtuple")
    return "\n".join([f"#: {path}", *lines, *(ast.unparse(ast.fix_missing_locations(f)) for f in found)])


if __name__ == "__main__":
    OUT.write_text("".join(section(p, HELPERS.get(p, "").split(), PARTS.get(p, "").split()) + "\n"
                           for p in sorted({*HELPERS, *PARTS})))
