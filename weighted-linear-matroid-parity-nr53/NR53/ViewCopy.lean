import NR53.ViewReturn
import NR53.Loops

/-! The copy-out phase is a usual scalar program. In particular it copies array entries and does not pass out a handle to a lazy row. -/
set_option autoImplicit false
namespace NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F]

namespace Scope

theorem Cell.computed (d : Cell F Y) :
    Computes F (fun _ : X => d.val) (fun _ => d.size) := by
  induction d with
  | nat n => exact ⟨.num n,fun _ => ⟨rfl,le_rfl⟩⟩
  | int z => exact ⟨.int z,fun _ => ⟨rfl,le_rfl⟩⟩
  | fld c => exact ⟨.lit c,fun _ => ⟨rfl,le_rfl⟩⟩
  | bit b => exact ⟨.bit b,fun _ => ⟨rfl,le_rfl⟩⟩
  | pair a b ha hb =>
    obtain ⟨p,e⟩ := ha
    obtain ⟨q,h⟩ := hb
    refine ⟨.pair p q,fun x => ?_⟩
    exact ⟨congrArg₂ Prod.mk (e x).1 (h x).1,Nat.add_le_add (e x).2 (h x).2⟩

theorem Seal.computed (d : Seal F Y) :
    Computes F (fun x : Y × ℕ => d.copy x.2 x.1) (fun x => d.charge x.2) := by
  induction d with
  | one => exact ⟨.fst,fun _ => ⟨rfl,le_rfl⟩⟩
  | @vec Z a =>
    have c : Computes F (fun x : (Mem Z × ℕ) × ℕ => x.1.1 x.2) (fun _ => 1) :=
      ⟨.seq (.pair (.seq .fst .fst) .snd) .get,fun _ => ⟨rfl,le_rfl⟩⟩
    exact (Computes.tabulate (t:=fun _ => 1) Computes.right a.computed c).mono
      (fun x => by rw [charge];omega)
  | pair a b ha hb =>
    obtain ⟨p,e⟩ := ha
    obtain ⟨q,h⟩ := hb
    refine ⟨.pair (.seq (.pair (.seq .fst .fst) .snd) p)
      (.seq (.pair (.seq .fst .snd) .snd) q),fun x => ?_⟩
    simp only [Code.run,Nat.zero_add,(e _).1,(h _).1,copy,charge,true_and]
    exact Nat.add_le_add (e _).2 (h _).2

end Scope

end NR53
