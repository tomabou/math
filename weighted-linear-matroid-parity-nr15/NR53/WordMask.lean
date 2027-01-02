import NR53.LadComplete

/-! The saved rows at an arbitrary depth of the numerical stack
are precisely the two incidences used by its minor. The pair at depth
zero also describes the update to the singleton mask. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ladder
open UMP.Root UMP.Root.UnitStep UMP.Root.UnitStep.Stack
variable {F V : Type} [Field F] [DecidableEq F]
namespace Scheme
variable {D : Scheme V} {k m b t : ℕ} {y z : Rack F}

def seat (p : ℕ × ℕ) (u : Fin 2) : ℕ := if u = 0 then p.1 else p.2

theorem touches {i j : D.R k} {p : (D.stack F k).T} {ps : Picks}
    (a : Agree (k+1) ps (D.named F k i j p)) {l : ℕ} (hl : l < k) (u : Fin 2) :
    (∃ x, seat (ps l) u = D.addr l x ∧
      (D.stack F k).grid.lo i j p l u = D.low l x) ∧
    (∃ x, seat (ps (l+1)) u = D.addr (l+1) x ∧
      (D.stack F k).grid.hi i j p l u = D.high l x) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change (D.R k × D.R k) × (D.stack F k).T at p
    obtain ⟨⟨e,f⟩,p⟩ := p
    have lower := named_lower a
    let b := (D.stack F k).grid
    change (∃ x, _ ∧ (b.add k (D.low k) (D.high k)).lo _ _ _ _ _ = _) ∧
      (∃ x, _ ∧ (b.add k (D.low k) (D.high k)).hi _ _ _ _ _ = _)
    by_cases eq : l = k
    · subst l
      refine ⟨⟨two e f u,?_,?_⟩,⟨two i j u,?_,?_⟩⟩
      · rw [named_last lower];by_cases h : u = 0 <;> simp [seat,two,h]
      · simp [Grid.add]
      · rw [named_last a];by_cases h : u = 0 <;> simp [seat,two,h]
      · simp [Grid.add]
    · simpa only [Grid.add,eq,↓reduceIte] using ih lower (by omega)

theorem source_effect {i j : D.R k} {p : (D.stack F k).T} {ps : Picks}
    (a : Agree (k+1) ps (D.named F k i j p)) (x : (D.stack F k).M) (z : D.R 0) :
    (D.stack F k).mask ((D.stack F k).d.commit x i j p) z = true ↔
    (D.stack F k).mask x z = true ∧ D.addr 0 z ≠ (ps 0).1 ∧ D.addr 0 z ≠ (ps 0).2 := by
  induction k with
  | zero =>
    cases p
    change UMP.Root.UnitStep.erase x i j z = true ↔ x z = true ∧ _
    rw [named_last a]
    by_cases u : z = i <;> by_cases v : z = j <;>
      simp [UMP.Root.UnitStep.erase,(D.list 0).inj.eq_iff,u,v]
  | succ k ih =>
    change (D.R k × D.R k) × (D.stack F k).T at p
    obtain ⟨⟨e,f⟩,p⟩ := p
    exact ih (named_lower a) x.2

/-! A capped history need not expose its final matrix. Recover the
remaining singleton rows by comparing recorded scalar addresses. -/
section
variable {x y' : (D.stack F k).M} {p : List (D.Word F k)}

theorem used_sources (run : Steps (D.stack F k).d (D.stack F k).chain x p y')
    (z : D.R 0) :
    (D.stack F k).mask y' z = true ↔ (D.stack F k).mask x z = true ∧
      ∀ u ∈ p, D.addr 0 z ≠ (D.names F k u 0).1 ∧ D.addr 0 z ≠ (D.names F k u 0).2 := by
  induction run with
  | done => simp
  | @more x y i j p qs _ _ ih =>
    have a : Agree (k+1) (D.named F k i j p) (D.named F k i j p) := fun _ _ => rfl
    rw [ih,source_effect a]
    simp only [List.forall_mem_cons,names,and_assoc]

def avoids (out : Output) (i : ℕ) :=
  ∀ j < out.1, i ≠ (out.2 j 0).1 ∧ i ≠ (out.2 j 0).2

theorem Records.mask {out : Output} (r : D.Records k b out p)
    (run : Steps (D.stack F k).d (D.stack F k).chain x (p.take (b*b)) y')
    (full : (D.stack F k).mask x = fun _ => true) (z : D.R 0) :
    (D.stack F k).mask y' z = true ↔ avoids out (D.addr 0 z) := by
  simp only [used_sources run,full,true_and,avoids,r.count]
  refine ⟨fun h i hi => ?_, fun h u hu => ?_⟩
  · rw [r.entry i hi 0 (by omega)]
    exact h _ (List.getElem_mem hi)
  · obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hu
    have v := h i hi
    rw [r.entry i hi 0 (by omega)] at v
    exact v

end

end Scheme

end NR53.Ladder
