import NR15.WP.Atlas

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


namespace Atlas
variable {p q o : Atlas R V A}

def touches (p : Atlas R V A) (i j k : ℕ) :=
  p.key k = p.key i ∨ p.key k = p.key j

def Weld (p q : Atlas R V A) (i j : ℕ) :=
  p.Next q ∧ q.key i = q.key j ∧
  (∀ u v, q.key u = q.key v ↔ p.key u = p.key v ∨ touches p i j u ∧ touches p i j v) ∧
  ∀ k, ¬ touches p i j k → q.group k = p.group k

theorem Weld.archived (v : Weld p q i j) (f : p.Fresh k) (a : k ≠ i) (b : k ≠ j) :
    q.Fresh k := by
  have n : ¬ touches p i j k := fun s => s.elim (fun e => a (f.1 i e.symm).symm)
    (fun e => b (f.1 j e.symm).symm)
  refine ⟨fun l e => f.1 l (((v.2.2.1 l k).mp e).resolve_right fun m => n m.2),?_⟩
  rw [v.2.2.2 _ n]
  exact f.2

theorem weld (g : DP.Open R V A) (v : Present R a) (x : p.Agrees i a) (y : p.Agrees j a)
    (d : Forest.Data) :
    ∃ q, Weld p q i j ∧ q.key = Forest.after d p.key (p.key i) (p.key j) := by
  classical
  obtain ⟨C,l,r,m⟩ := Cut.merge g.dag g.live v x y
  let s := Forest.after d p.key (p.key i) (p.key j)
  let z := fun k => if touches p i j k then C else p.group k
  have eq (u v : ℕ) : s u = s v ↔ p.key u = p.key v ∨ touches p i j u ∧ touches p i j v := by
    unfold s; rw [Forest.after_iff]
    unfold touches;grind

  have part (u) : (z u).part = DP.cell V s u := by
    unfold z
    split
    · rw [m];ext t
      simp only [mem_union,mem_iff,mem_cell,eq,touches] at *
      grind
    ext t
    simp only [mem_iff,mem_cell,eq];grind
  have same {a b} (e : s a = s b) : z a = z b := by
    unfold z
    rcases (eq a b).mp e with h|⟨h,k⟩
    · by_cases v : p.touches i j a
      · have u : p.touches i j b := by unfold touches at *; rwa [← h]
        rw [ite_eq_left v,ite_eq_left u]
      have u : ¬p.touches i j b := by unfold touches at *; rwa [← h]
      rw [ite_eq_right v,ite_eq_right u,p.same h]
    rw [ite_eq_left h,ite_eq_left k]
  refine ⟨⟨s,z,part,@same⟩,⟨⟨fun _ _ e => (eq _ _).mpr (.inl e),?_⟩,
      (eq i j).mpr (.inr ⟨.inl rfl,.inr rfl⟩),eq,fun k n => ite_eq_right n⟩,rfl⟩
  intro t
  change (p.group t).Below (z t)
  unfold z
  split
  next h =>
    rcases h with e|e
    · rwa [p.same e]
    rwa [p.same e]
  exact (Next.refl p).2 t

theorem Agrees.spread (u : p.Agrees i a) (v : Weld p q i j) : q.Agrees j a :=
  (u.later v.1).as v.2.1

theorem Agrees.join (u : p.Agrees j a) (v : Weld p q i j) : q.Agrees i a :=
  (u.later v.1).as v.2.1.symm

end Atlas
end NR15.WP
