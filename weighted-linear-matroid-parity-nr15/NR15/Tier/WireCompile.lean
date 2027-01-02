import NR15.Tier.WireRestore
import NR15.Tier.WireReuse

/-! Strengthening of NR53.TrailCard with a lift of all ordinary
input coordinates maintained simultaneously. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Bands
open NR15.Tier.Wire
open Finset Matrix Skew Skew.Hubs Front Wedge Classical Packing

section
variable {F : Type} [Field F] {n : ℕ} {γ : Fin n → Bool}
  {p s r w : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k l : Fin n}
  {L G : Set (Fin n)} {a b root : Fin n → Fin n}
  {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {d : Plate F n} {P : FamilyOut F (Fin n)} {t : ℕ}
variable {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F}

section
variable {g : E → Key n} {e f : E} {x y : V}
open PlateUse

/-! Temporary pairs can have different signs. They never carry
a saved plate, hence equality of signs is needed only on live piles. -/
structure Active (γ : Fin n → Bool) (s : Fin n → ℤ) (root : Fin n → Fin n)
    (h : Fin n → Pile F) : Prop where
  label : ∀ i, s i = 1 ↔ γ i = true
  mate : ∀ i, ∃ k, k ≠ i ∧ root k = root i
  equal : ∀ i k, root i = root k → 0 < (h i).2.1 → s i = s k

theorem Active.prev (f : Active γ s root h) (o : Split h h' a b j) :
    Active γ s root h' := by
  refine ⟨f.label,f.mate,fun i k e r => f.equal _ _ e ?_⟩
  by_cases t : a i = j
  · exact o.room i t
  rwa [← (o.outside i t).2]

section
variable (o : Split h h' a b j) (u₀ : parts γ h a)
  (R : Registry γ h' b T D g) (S : T.Sound D s w root a p M)
include o u₀ R S

theorem simple_live (f : Active γ s root h) (z : ¬ IndexStack.wide j (fiber a j))
    (sig : s j = 1 ∨ s j = -1) : T.SimplePart root a s j := by
  have two : ∀ i k, a i = a j → a k = a j → i ≠ k → i = j ∨ k = j := by
    intro i k v l b
    by_cases e : i = j
    · exact .inl e
    exact .inr (by by_contra y;exact z ⟨i,k,v.trans o.own,l.trans o.own,e,y,b⟩)
  have mates : ∀ i, a i = a j → root i = root j := by
    obtain ⟨k,y,u⟩ := f.mate j
    intro i v
    by_cases e : i = k
    · exact e ▸ u
    rw [(two i k v (S.cover _ _ u) e).resolve_right y]
  exact ⟨fun e m => z (previous_wide o u₀ R e m),mates,two,
    fun i l => f.equal _ _ (mates i l) (o.room i (l.trans o.own)),sig⟩

end

/-! When the row set does not change, the old cut still describes every ray of the merged component except possible original columns. -/
section
variable (o : Split h h' a b j) (u₀ : parts γ h a)
  (R : Registry γ h' b T D g) (S : T.Sound D s w root a p M)

section

include o u₀ R S

theorem fixed_live (f : Active γ s root h)
    (r : rows γ (fiber b j) = rows γ (fiber a j))
    (q : T.toFieldBook.fixedSite x) (t : a (T.anchor x) = j) : b (T.anchor x) = j := by
  have mem : ∀ i, a i = j → γ i = true → b i = j := by
    intro i m y
    exact (in_rows.mp (show i ∈ rows γ (fiber b j) by rw [r];exact in_rows.mpr ⟨m,y⟩)).1
  obtain ⟨i,rfl⟩ := T.names.surjective x
  rcases i with i|⟨e,c⟩
  · change a (T.anchor (T.names.first i)) = j at t
    change b (T.anchor (T.names.first i)) = j
    rw [S.original] at t ⊢
    rcases q with l|⟨e,c,m⟩
    · exact mem _ t ((f.label i).mp ((S.fits.realSide i).symm.trans l))
    simp [Names.extra] at m
  have e₁ : T.anchor (T.names.extra e c) = (g e).2 := by
    cases c
    · exact R.anchor e
    exact (S.pair e).symm.trans (R.anchor e)
  change a (T.anchor (T.names.extra e c)) = j at t
  change b (T.anchor (T.names.extra e c)) = j
  rw [e₁] at t ⊢
  obtain ⟨L,l,w,_⟩ := R.valid e
  obtain ⟨i,m,u⟩ := l.row (o.back u₀ _ (o.lower _)) w
  have y : b i = b (g e).2 := l.sub m
  exact y.symm.trans (mem i ((o.parent i).symm.trans
    ((congrArg a y).trans ((o.parent _).trans t))) u)

theorem pivot_live (f : Active γ s root h) (q : marked γ h' b (token γ a j)) :
    ∃ e, g e = token γ a j ∧ T.Reusable D a j e := by
  obtain ⟨l,w,m⟩ := o.prior_key u₀ q
  obtain ⟨e,ge,v⟩ := R.current _ l w
  refine ⟨e,ge.trans m,v.top,v.central,?_⟩
  intro x t
  rw [v.sites _ t]
  change (b (T.anchor x) = b j ∧ _) ↔ (a (T.anchor x) = a j ∧ _)
  rw [l,o.own]
  exact and_congr_left' ⟨fun y => (o.parent _).symm.trans ((congrArg a y).trans o.own),
    fixed_live o u₀ R S f (congrArg Prod.fst m) t⟩

end

def Traced (A : Matrix (Fin n) (Fin n) F) (root : Fin n → Fin n) (γ : Fin n → Bool)
    (s p : Fin n → ℤ) (h : Fin n → Pile F) (a : Fin n → Fin n)
    (B : Matrix (Fin n) (Fin n) F) (u : Fin n → Fin n → F) : Prop :=
  ∃ (E V : Type) (_ : Fintype E) (_ : Fintype V) (_ : DecidableEq V)
    (T : Board F (Fin n) E V) (D : Trail V) (g : E → Key n)
    (M : Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F),
    Registry γ h a T D g ∧ Evolution F γ root s h a p T D g ∧
      T.Sound D s (startPrices h a p) root a p M ∧ M B = A ∧ ∃ R, Trace T root a A B u R

theorem Traced.base (r : parts γ h a) (q : Reader.Binary root) (m : Settlement A root s p h a B u)
    (zero : ∀ i, (h i).2.1 = 0) : Traced A root γ s p h a B u := by
  obtain ⟨t,y⟩ := m.view.base_eq zero m.clean
  have price : startPrices h a p = p :=
    funext fun i => original_base (m.valid _) (zero i) i _ _
  refine ⟨Empty,Fin n,inferInstance,inferInstance,inferInstance,Board.initial F s p,
    Trail.blank (Fin n),Empty.elim,id,?_,.base zero y,?_,t.symm,?_⟩
  · have small (k : Fin n) (f : a k = k) : ¬ IndexStack.wide k (fiber a k) := by
      rintro ⟨i,l,v,w,g,p,t⟩
      exact t (q i k l (y _ _ ((show a i = k from v).trans f.symm))
        (y _ _ ((show a l = k from w).trans f.symm)) g p)
    refine ⟨fun e => Empty.elim e,fun e => Empty.elim e,?_,fun e => Empty.elim e,fun k f w => (small k f w).elim⟩
    rintro z ⟨L,l,v,_⟩
    have fixed := m.view.fixed z.2
    exact (small _ fixed (lift_wide v (l.hit (r _ fixed)).1 l.sub _)).elim
  · rw [price]
    exact (Board.start_sound s p root).coarsen m.view.covers
  have b : u = axis F := by
    funext i
    cases m.view.here i with
    | leaf _ _ _ _ q => exact q i rfl
    | node _ _ _ q =>
      have t := q.exists_at i rfl
      rw [zero] at t
      omega
  rw [b,t]
  exact ⟨_,Trace.start _ _ _ _ _⟩

/-! Reassemble a saved plate. Each case returns its own matrix, exact model, unique address assignment and erased construction trace. -/
theorem Traced.step (r : parts γ h a) (f : Active γ s root h) (m : Settlement A root s p h a B u)
    (z : Branch s p h a j d P t)
    (eq : ∀ i, u i = act j (scalar a j d) (v i))
    (b : Traced A root γ s (earlier a j d p) (previous a j d h) (pin a j d)
      (PlateUse.prior a j d B) v) :
    Traced A root γ s p h a B u := by
  obtain ⟨E,V,_,_,_,T,D,g,M,R,Y,S,y,X,VX⟩ := b
  have o := opening m.view.fixed z
  have data : Frame γ root s p h a j d P t T D g :=
    ⟨z,m.view.fixed,r,R,_,_,S⟩
  rw [z.unchanged] at S
  have H := S.coarsen (b:=a) (fun i k t => (o.parent _).symm.trans
    ((congrArg a t).trans (o.parent k)))
  have U := H.localize z.charged (Branch.inside (a:=a) (j:=j) (d:=d))
  have tr := (VX.coarsen (b:=a) (fun i k t => (o.parent _).symm.trans
    ((congrArg a t).trans (o.parent k)))).warm
      (C:=PlateUse.block a j d) (L:=singleShear j (scalar a j d) B) rfl
  have G := R.install (PlateUse.block a j d)
  have q := z.shears (m.sign _)
  have cy : scalar a j d j = 0 := by simp [PlateUse.scalar,replacePart,z.fixed,z.info.pinned]
  by_cases w : IndexStack.wide j (fiber a j)
  · by_cases e : marked γ (previous a j d h) (pin a j d) (token γ a j)
    · have m_alt := m.alt
      obtain ⟨l,m,v⟩ := pivot_live o r R H f e
      have v' : (placed T a j d).Reusable D a j l := ⟨v.top,v.central,v.sites⟩
      have b := U.reuse v' q cy t
      rw [z.recover] at b
      exact ⟨E,V,inferInstance,inferInstance,inferInstance,_,_,g,_,register_reuse o r G U _ t m v',.again data Y m v,b,y,_,tr.reuse U q eq m_alt cy v' t⟩
    have b := U.mount q t
    rw [z.recover] at b
    exact ⟨Option E,Extended V,inferInstance,inferInstance,inferInstance,_,_,_,_,register_new o r G U _ t w e,.fresh data Y w e,b,y,_,tr.fresh U q eq m.alt t⟩
  have v := simple_live o r R H f w (m.sign _)
  have v' : (placed T a j d).SimplePart root a s j :=
    ⟨v.pure,v.mates,v.two,v.same,v.signed⟩
  have b := U.reset v' q cy t
  rw [z.recover] at b
  exact ⟨E,V,inferInstance,inferInstance,inferInstance,_,D,g,_,register_reset o r G t w,.reset data Y w v,b,y,_,tr.reset U q eq m.alt cy v' t⟩

end

/-! Complete compression by well-founded descent on the number of saved frames. The count of installed pairs only depends on distinct keys. -/
section
variable {g : E → Key n} {e f : E}

theorem compile_trace {p : Fin n → ℤ} {h : Fin n → Pile F} {a : Fin n → Fin n}
    {B : Matrix (Fin n) (Fin n) F} {u : Fin n → Fin n → F}
    (r : parts γ h a) (q : Reader.Binary root) (f : Active γ s root h)
    (m : Settlement A root s p h a B u) :
    Traced A root γ s p h a B u := by
  by_cases empty : ∀ i, (h i).2.1 = 0
  · exact .base r q m empty
  obtain ⟨i,ne⟩ := not_forall.mp empty
  obtain ⟨d,P,t,z⟩ := m.find ne
  obtain ⟨v,b,e⟩ := m.map_prior z
  exact Traced.step r f m z e (compile_trace ((opening m.view.fixed z).back r) q (f.prev (opening m.view.fixed z)) b)
termination_by mass h
decreasing_by exact z.less

end
end
end
end NR53.Phys.Bands
