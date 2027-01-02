(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.auto.cpp.prelude.proof.
Require Import skylabs.brick.libstdcpp.allocator.spec.
Require Import skylabs.brick.libstdcpp.vector.spec.

Require Import skylabs.brick.libstdcpp.test.vector.erase_ub_cpp.

(** * The vector [erase] spec rejects the past-the-end iterator

    [erase_end] gets stuck on [1 < 1]; see erase_ub_proof.expected. *)

(* As in test_cpp_proof.v. *)
#[local] Instance SplitRecord_prod A B : SplitRecord (@prod A B) := {}.

Section with_cpp.
  Context `{Σ : cpp_logic} {σ : genv}.

  (* [erase] takes the iterator by value, and the implementation can copy it
     ([class.temporary]/3). This instance lets [go] do the copy with the
     iterator's move constructor, in one goal. *)
  #[local] cpp.transparent_copies (std.vector.iterator.N_base true "int" (std.allocator.T "int"))
    prefix "const_iter_" from source
    with (fun q (st : ptr * Z) => std.vector.iterator.R_const "int" q st.1 st.2).

  cpp.spec "erase_end()" from source as erase_end_spec with (\post emp).
  Lemma erase_end_ok : verify[source] erase_end_spec.
  Proof.
    verify_spec.
    go. Show. Fail Qed.
  Abort.
End with_cpp.
