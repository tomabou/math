import NR15.Lith.Isle
import NR15.Lith.Along
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset Matrix NR53.Phys
open NR53.Front NR53.Phys.Reader NR53.Branched.Refill
variable {F : Type} [Field F] [DecidableEq F] {n o m k : ℕ}
  {x : Refill.File F} {r : Bool} {i j : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root g : Fin n → Fin n} {h : Fin n → Pile F}
  {C N : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
variable {G : Fin n → FamilyOut F (Fin n)} {f d : Ext F (Fin n → F) →ₗ[F] F}
  {X Y Z : List (Fin n)} {a b : Fin n → F}


set_option maxHeartbeats 800000 in
theorem travel (q : Orders x r o α π p s P₀ A₀)
    (bin : Binary root) (label : ∀ k, x.root k.val = (root k).val)
    (a : α.Pairs (fun j i => root j = j ∧ root i = j))
    (even : α.EvenFees π) (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (clean : (tag x n).Fresh o α.zone) (fits : FitsInside α A₀ C)
    (pick : Pick α X) (obs : Watch f d α π p s A₀ X)
    (od : ∀ i, s i % 2 = 1) (low : o ≤ k) (high : k < o+α.nodes)
    (safe : ∀ i ∈ X, ¬(tag x n).zone k i) :
    HasIsle x root C (d-f) k := by
  induction q generalizing X with
  | void | pair => simp [Structure.nodes] at high; omega
  | @merge o α β _ _ _ _ _ _ _ c b w h t =>
    cases pick with
    | @both _ _ X Y z y =>
      have g := c.kept.taped.built
      have u := b.kept.taped.built
      obtain ⟨l,v⟩ := fits.join g.confined u.confined w
      by_cases p₁ : k < o+α.nodes
      · exact h a.1 even.1 (fun _ e => base _ (.inl e)) (fun _ e => paint _ (.inl e))
          (clean.sub Set.subset_union_left) l z (obs.left g u w z y) od low p₁
          (fun _ r => safe _ (List.mem_append.mpr (.inl r)))
      rw [Structure.nodes,← Nat.add_assoc] at high
      exact t a.2 even.2 (fun _ e => base _ (.inr e)) (fun _ e => paint _ (.inr e))
        (clean.next w c.kept.taped.span) v y (obs.right g u w z y) od (le_of_not_gt p₁) high
        (fun _ r => safe _ (List.mem_append.mpr (.inr r)))
  | @raise o α π p s P B l j v r₁ A c pos held allow legal off cross small range all entry data ih =>
    have g := c.kept.taped.built
    rw [Structure.nodes,← Nat.add_assoc] at high
    by_cases p₁ : k < o+α.nodes
    · cases pick with
      | high m =>
        exact ih a even base paint clean (fits.down g cross) m
          (obs.low r₁ legal allow od pos) od low p₁ safe
    obtain rfl : k = o+α.nodes := by omega
    have t : X = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun i m => safe _ m ((entry.area i).mpr (pick.belongs i m)))
    subst X
    obtain ⟨g',G,z⟩ := placed c bin label a even base paint clean (fits.down g cross)
    exact shore z g held allow legal off cross entry data paint fits base
      (damp r₁ (obs.post.sub obs.old) legal allow od pos held obs.test.silent
        (.raise g pos held allow legal off small range all) g.confined (all _ pos)) od
  | adjust u v y h =>
    exact h a (even.congr (fun _ t => (y _ t).1.symm))
      (fun _ t => (y _ t).1.trans (base _ t)) (fun _ t => (y _ t).2.2.trans (paint _ t))
      clean fits pick (obs.adjust u.kept.taped.built.confined pick y) v low high safe

end NR15.Lith
