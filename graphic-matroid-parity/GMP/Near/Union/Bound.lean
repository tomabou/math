import GMP.Near.Union.Search

/-!
# Search guarantee with a reusable cache

The bank of the local list routine and the cache account are
kept separately. A successful query pays for one path. A failed
query needs only the fixed per-call allowance. The cache can be
reused under every change described by `Advances`.
-/

namespace GMP.Near.Union

open GMP.Cluster GMP.Cost

variable {E : Type} {W U : World E} {b : Backend E} {C H A : ℕ}
    {s : Local E} {a : Cache} {c : Call}

def funds (W : World E) (A : ℕ) (s : Local E) :=
  W.bank s.1 + A*(3*credit s.2)

def ReadyAt (W : World E) (s : Local E) := W.valid s.1 ∧ Stored W s.2

def allowance (W : World E) (A r : ℕ) := 16+A*(1+extra W r)

theorem install_spec (W : World E) (A : ℕ) :
    let y := install (W.g,W.copies)
    Stored W y.1 ∧ y.2+A*(3*credit y.1) ≤ 9+(3+6*A)*slots W.g W.copies := by
  have le := credit_le (Array.replicate (slots W.g W.copies) 0)
  rw [Array.size_replicate] at le
  have mul := Nat.mul_le_mul_left A (Nat.mul_le_mul_left 3 le)
  simp only [install,Cost.bind,Cost.sub,size,Cost.add,Cost.mul,alloc]
  refine ⟨Stored.zero W,?_⟩
  unfold slots count at mul ⊢
  simp only [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm A 3,Nat.mul_left_comm A 2] at mul ⊢
  omega

def first (s : Local E) (c : Call) : Machine E :=
  ((s,#[((0 : ℕ),visit c.2.1)]),1,0)

theorem start_eq (z : Context) (s : Local E) :
    start (z,s) = (((10*s.2.size+4,z),first s z.2),15) := rfl

theorem begin_run (hc : W.Legal c) (h : ReadyAt W s) :
    Running W c [visit c.2.1] (first s c) ∧
      Enough W [visit c.2.1] (first s c) (10*s.2.size+4) := by
  have stack := (Stack.nil (b := #[])).push (visit c.2.1)
  refine ⟨⟨h.1,h.2,initial W hc _,stack,rfl⟩,?_⟩
  simp only [Enough,first,List.length_singleton,active_visit,active_nil,Nat.mul_zero,
    Nat.add_zero]
  exact sufficient h.2 hc

theorem search_spec (bound : HeaderBound b H) (laws : Laws b W C) (hc : W.Legal c)
    (h : ReadyAt W s) :
    let z := search b ((W.g,c),s)
    let A := H+C+23
    ReadyAt W z.1.1 ∧ W.Answer c z.1.2 ∧
      z.2+funds W A z.1.1 ≤ funds W A s + allowance W A z.1.2 := by
  obtain ⟨ok,fuel⟩ := begin_run hc h
  obtain ⟨done,pay⟩ := loop_spec bound laws hc ok (List.cons_ne_nil _ _) fuel 0
  simp only [search,start_eq,Cost.bind,walk,repeatUntil,readout]
  refine ⟨⟨done.valid,done.stored⟩,done.answer,?_⟩
  simp only [funds,allowance,first,List.length_singleton,active_visit,active_nil,
    Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_one] at pay ⊢
  omega

theorem ready_later (h : ReadyAt W s) (a : Advances W U)
    (e : E) (he : U.valid e) : ReadyAt U (e,s.2) :=
  ⟨he,h.2.later a⟩

theorem search_bound (b : Backend E) : ∃ H, HeaderBound b H :=
  (instructionFormula b).bounded

end GMP.Near.Union
