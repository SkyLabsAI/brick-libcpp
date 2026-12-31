(**
Tentative Specifications for <string>
*)
Require Import skylabs.auto.cpp.prelude.spec.
Require Import skylabs.auto.cpp.elpi.derive.
Require Import skylabs.auto.cpp.hints.const.
Require Import skylabs.auto.cpp.minimize.
Require Import skylabs.cpp.spec.concepts.
Require Export skylabs.cpp.string.

Require Import skylabs.brick.libstdcpp.string.inc_string_cpp.

(**
Model of basic_string<char>/basic_string<char8>.

NOTE: the type `bs` is only suitable for the `char` and `char8` specializations.

To support wider character types, we need to generalize this to something like `list N` or
`list PrimInt63`.
*)
#[global] Abbreviation string_type := bs (only parsing).

Parameter basic_stringR :
  forall `{Σ : cpp_logic} {σ : genv} (value_type : type), cQp.t -> string_type -> Rep.

#[global] Instance basic_string_DefaultValue :
  DefaultValue
    "std::__cxx11::basic_string<char, std::char_traits<char>, std::allocator<char>>"%cpp_type
    BS.t :=
  {| default_val := BS.EmptyString |}.

(** [cpp.class] uses this instance to find the model and the [Rep] of a
    <<std::string>> field. *)
#[global] Instance basic_string_BundledRep `{Σ : cpp_logic} {σ : genv} :
  BundledRep
    "std::__cxx11::basic_string<char, std::char_traits<char>, std::allocator<char>>"%cpp_type
    BS.t :=
  {| objR := basic_stringR "char" |}.

(** [cpp.spec ... default] uses this instance to specify <<std::string>>
    parameters and results. *)
#[global] Instance basic_string_RepFor `{Σ : cpp_logic} {σ : genv} :
  rep.RepFor.DefaultRep
    "std::__cxx11::basic_string<char, std::char_traits<char>, std::allocator<char>>"
    (basic_stringR "char") := {}.

Definition basic_string_tu : translation_unit :=
  vm_computed_minimized source
    ["std::__cxx11::basic_string<char, std::char_traits<char>, std::allocator<char>>"%cpp_name].

Section with_cpp.
  Context `{Σ : cpp_logic, σ : genv}.

  #[only(cfracsplittable)] derive basic_stringR.

  (** Only for <<char>>: [derive] would state this type for each [value_type]. *)
  #[global] Declare Instance basic_stringR_type_ptr :
    Typed2 "std::__cxx11::basic_string<char, std::char_traits<char>, std::allocator<char>>"
      (basic_stringR "char").

  #[global] Instance: Cbn (Learn (learn_eq ==> any ==> learn_eq ==> learn_hints.fin) basic_stringR) := ltac:(solve_learnable).

  (** Const-qualification of a <<std::string>>: [wp_make_const] and
      [wp_make_mutable] at a <<const std::string>> local move the [cQp.t] and
      change nothing else.

      An axiom, since [basic_stringR] is abstract: [wp_const] at a class
      descends into its fields, which [basic_stringR] does not expose. It is
      [const.CONST1] at [basic_string_tu], so it holds only at full ownership
      and only in clients containing the string class and its dependencies. *)
  Axiom basic_stringR_const :
    const.CONST1 basic_string_tu "std::__cxx11::basic_string<char, std::char_traits<char>, std::allocator<char>>" (basic_stringR "char").
  Definition basic_stringR_const_C := [CANCEL] basic_stringR_const.

End with_cpp.

#[global] Hint Resolve basic_stringR_const_C : br_hints.
