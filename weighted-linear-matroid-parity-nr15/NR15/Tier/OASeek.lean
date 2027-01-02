import NR15.Tier.OAGlueCost
/-! Single-pass maximization on a sparsely presented set. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

abbrev Index := Bool × ℕ
def take (ok : Bool) (v : Mem ℕ) (b : Index) (i : ℕ) : Index :=
  if ok then if b.1 then if v b.2 < v i then (true,i) else b else (true,i) else b
def seek (src : Mem ℕ) (ok : Mem Bool) (v : Mem ℕ) (n : ℕ) :=
  NR53.scan (false,0) (fun j b => take (ok (src j)) v b (src j)) n

def Leads (D : Set ℕ) (v : Mem ℕ) (b : Index) :=
  (b.1 = true → b.2 ∈ D) ∧ ∀ i ∈ D, b.1 = true ∧ v i ≤ v b.2

theorem leads {D : Set ℕ} {b : Index} {v : Mem ℕ} (a : Leads D v b) (i : ℕ) :
    Leads (insert i D) v (take true v b i) := by
  rw [take,if_pos rfl]
  split
  next t =>
    split
    next z =>
      refine ⟨fun _ => Set.mem_insert ..,?_⟩
      rintro j (rfl|p)
      · exact ⟨rfl,le_rfl⟩
      exact ⟨rfl,(a.2 j p).2.trans z.le⟩
    next z =>
      refine ⟨fun _ => .inr (a.1 t),?_⟩
      rintro j (rfl|p)
      · exact ⟨t,le_of_not_gt z⟩
      exact a.2 j p
  next t =>
    refine ⟨fun _ => Set.mem_insert ..,?_⟩
    rintro j (rfl|p)
    · exact ⟨rfl,le_rfl⟩
    exact (t (a.2 j p).1).elim

theorem scan_leads (src v : Mem ℕ) (ok : Mem Bool) (n : ℕ) :
    Leads {i | ∃ j < n, src j = i ∧ ok i = true} v (seek src ok v n) := by
  induction n with
  | zero => simp [Leads,seek,NR53.scan]
  | succ n ih =>
    let D := {i | ∃ j < n, src j = i ∧ ok i = true}
    rw [show seek src ok v (n+1) = take (ok (src n)) v (seek src ok v n) (src n)
      from rfl]
    have p : {i | ∃ j < n + 1, src j = i ∧ ok i = true} =
        if ok (src n) then insert (src n) D else D := by
      ext i
      split
      next t =>
        constructor
        · rintro ⟨j,w,rfl,u⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp w with e|rfl
          · exact .inr ⟨j,e,rfl,u⟩
          exact .inl rfl
        rintro (rfl|⟨j,w,rfl,u⟩)
        · exact ⟨n,by omega,rfl,t⟩
        exact ⟨j,by omega,rfl,u⟩
      next t =>
        constructor
        · rintro ⟨j,w,rfl,u⟩
          exact ⟨j,lt_of_le_of_ne (by omega) (fun e => t (e ▸ u)),rfl,u⟩
        rintro ⟨j,w,rfl,u⟩
        exact ⟨j,by omega,rfl,u⟩
    rw [p]
    cases ok (src n)
    · exact ih
    exact leads ih _

end NR15.Tier.OA
