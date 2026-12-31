Require Import skylabs.auto.cpp.prelude.proof.
Require Import skylabs.brick.libstdcpp.string.pred.
Require skylabs.brick.libstdcpp.test.vector.cpp_class.test_cpp.
#[local] Abbreviation source := test_cpp.source.

(** Unlike in [string.v], no [cpp.class] command registers <<std::string>>: the
    instances of [string.pred] are enough. *)

(* [BundledRep] gives the model and the rep of the field. *)
NES.Begin WithString.
  cpp.class "WithString" prefix "" from source dataclass { default_specs }.
NES.End WithString.

Goal WithString.s WithString.default = BS.EmptyString.
Proof. reflexivity. Qed.

Section with_cpp.
  Context `{Σ : cpp_logic} {σ : genv}.

  Goal forall q m,
    WithString.R q m =
    (o_field σ "WithString::s" |-> basic_stringR "char" q (WithString.s m) **
     structR "WithString" q)%I.
  Proof. intros. by rewrite WithString.R.unlock. Qed.

  (* Only the rep of a [char] string gives the type <<std::string>>. *)
  #[local] Abbreviation string_name :=
    "std::__cxx11::basic_string<char, std::char_traits<char>, std::allocator<char>>"%cpp_name.
  Goal Typed2 string_name (basic_stringR "char").
  Proof. apply _. Qed.
  Goal Typed2 string_name (basic_stringR "wchar_t").
  Proof. Fail apply _. Abort.

  (* [RepFor] gives a default spec to the functions that take a string. *)
  cpp.spec "read_str(const std::__cxx11::basic_string<char, std::char_traits<char>, std::allocator<char>>&)"
    from source as read_str_spec default.
  cpp.spec "size_str(const WithString&)" from source as size_str_spec default.
End with_cpp.
