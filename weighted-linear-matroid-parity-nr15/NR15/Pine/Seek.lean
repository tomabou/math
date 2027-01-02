import NR15.Pine.Mirror

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pine


open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Front NR15.Cedar
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l r d p : ℕ} [NeZero n]
  {x y : Tableau F} {i j : Fin n} {κ κ' : Replace.Packet F}
  {θ : Bool} {α β : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {μ : Fin n → Prop}


open NR15.Canopy NR53.Phys NR53.Phys.Roll NR53.Phys.Reader.Collect
variable {t u v b m : ℕ} {f g : Replace.Packet F} {a₀ : Entry F}
  {xs : List (Entry F)} {X Y : Refill.File F} {U : Set (Fin n)}

theorem Shape.peak (h : Shape n f) (p : t ≤ f.1) (d : k < t) (a : i ∈ Old.area n f k) :
    ∃ r, Top n f t r ∧ k ≤ r ∧ i ∈ Old.area n f r := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases b : i ∈ Old.area n f t
    · exact ⟨t,terminal ..,Nat.le_of_lt_succ d,b⟩
    rcases (Nat.le_of_lt_succ d).eq_or_lt with rfl|d
    · exact False.elim (b a)
    obtain ⟨r,v,e,c⟩ := ih (Nat.le_of_succ_le p) d
    refine ⟨_,⟨Nat.lt_succ_of_lt v.bound,?_⟩,e,c⟩
    intro l m w
    rcases (Nat.le_of_lt_succ w).eq_or_lt with rfl|w
    · exact Set.disjoint_left.mpr (fun _ hi hj => b (h.nested m.le p hi hj c))
    exact v.end_at _ m w

theorem Echo.seek (w : Echo n f g Z t u) (h : Shield n f Z t) (b : Shield n g Z u)
    (d : k < t) (z : i ∈ Z) (m : i ∈ Old.area n f k) :
    ∃ l < u, PairedRow n f g k l ∧ Echo n f g (Old.area n f k) k l := by
  induction t using Nat.strong_induction_on generalizing u Z with
  | h t ih =>
    obtain ⟨r,v,e,c⟩ := h.form.peak h.bound d m
    have y := h.sub _ v.bound i z c
    obtain ⟨s,V,q⟩ := w.mirror v h b y
    have a := w.pair v V y q
    rcases e.eq_or_lt with rfl|e
    · exact ⟨s,V.bound,a⟩
    have h₀ := h.form.shield (v.bound.trans_le h.bound)
    have b₀ := b.form.shield (V.bound.trans_le b.bound)
    rw [← q] at b₀
    obtain ⟨l,t',p⟩ := ih r v.bound a.2 h₀ b₀ e c
    exact ⟨l,t'.trans V.bound,p⟩

theorem Echo.last (h : Shield n f Z (t+1)) (b : Shield n g Z (u+1))
    (a₀ : Earlier n f Z f.1) (b₀ : Earlier n g Z g.1)
    (y : Old.area n f t ⊆ Z) (z : Old.area n g u ⊆ Z)
    (w : Echo n f g Z (t+1) (u+1)) : Old.area n f t = Old.area n g u := by
  obtain ⟨l,c,q⟩ := w.mirror (terminal ..) h b y
  obtain ⟨k,a,p⟩ := w.symm.mirror (terminal ..) b h z
  rcases (Nat.le_of_lt_succ c.bound).eq_or_lt with rfl|l₀
  · exact q
  rcases (Nat.le_of_lt_succ a.bound).eq_or_lt with rfl|k₀
  · exact p.symm
  obtain ⟨i,m,e⟩ := a₀ h.bound a (terminal ..) k₀ (p ▸ z) y
  obtain ⟨j,r,d⟩ := b₀ b.bound c (terminal ..) l₀ (q ▸ y) z
  exact False.elim ((e _ (q.symm ▸ r)).not_ge (d _ (p.symm ▸ m)).le)

theorem Echo.peel (h : Shield n f Z (t+1)) (b : Shield n g Z (u+1))
    (a₀ : Earlier n f Z f.1) (b₀ : Earlier n g Z g.1)
    (y : Old.area n f t ⊆ Z) (z : Old.area n g u ⊆ Z)
    (w : Echo n f g Z (t+1) (u+1)) : PairedRow n f g t u ∧ Echo n f g Z t u := by
  have q := w.last h b a₀ b₀ y z
  obtain ⟨a,p⟩ := w.pair (terminal ..) (terminal ..) y q
  refine ⟨a,fun i m => ?_⟩
  by_cases c : i ∈ Old.area n f t
  · exact p i c
  exact (skipped c).symm.trans ((w i m).trans (skipped (q ▸ c : i ∉ Old.area n g u)))

theorem PairedRow.data (c : PairedRow n f g k l) (w : ∃ i, i ∈ Old.area n f k) :
    (f.2.1.2 k).1 = (g.2.1.2 l).1 ∧
    (f.2.1.2 k).2.2.2.1.toNat = (g.2.1.2 l).2.2.2.1.toNat ∧
    ∀ i ∈ Old.area n f k, f.2.2 k i.val = g.2.2 l i.val := by
  obtain ⟨i,h⟩ := w
  have e := c.col i h
  have p : (f.2.1.2 k).1 = (g.2.1.2 l).1 := congrArg (fun u : Entry F => u.1) e
  refine ⟨p,congrArg (fun a => a.2.1) e,?_⟩
  intro j m
  have d := congrArg (fun a => a.2.2) (c.col j m)
  simp only [item,p,sub_left_inj] at d
  exact d

theorem facts (v : Legal n X.tape) (v' : Legal n Y.tape) (c : PairedRow n X.tape Y.tape k l)
    (u : k < X.count) (u' : l < Y.count) :
    Vote.Match X Y (Function.Embedding.refl (Fin n)) k l ∧
      ∀ i : Fin n, Selected Y n l i → X.vectors k i.val = Y.vectors l i.val := by
  obtain ⟨i,j,g⟩ := v.named k u
  obtain ⟨e,d,a⟩ := c.data ⟨i,j⟩
  have q (i : Fin n) : Selected Y n l i ↔ Selected X n k i := Set.ext_iff.mp c.zone.symm i
  have m := v.pos k u
  have b := v'.pos l u'
  refine ⟨⟨q,fun i _ => ⟨i,rfl⟩,fun i => ?_,?_⟩,fun i y => a i ((q i).mp y)⟩
  · change (X.tape.2.1.2 k).1 = i.val ↔ (Y.tape.2.1.2 l).1 = i.val
    rw [e]
  exact (Int.toNat_of_nonneg m.le).symm.trans
    ((congrArg Nat.cast d).trans (Int.toNat_of_nonneg b.le))

end NR15.Pine
