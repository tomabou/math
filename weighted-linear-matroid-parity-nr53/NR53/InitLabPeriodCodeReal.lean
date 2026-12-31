import NR53.InitLabPeriodStatusView
import NR53.InitLabPeriodTaggedTree
import NR53.WideLabUpperLocalPair

/-! A retained top record has a known time and exactly the designated set of active axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
section
open Matrix Finset Skew Wedge Spin Spin.Deferred Front Phys Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d h o k r : ℕ}
  {i j : Fin n} {x : Refill.File F} {a : Bool} {v : Fast.Ranges} {name tip : Mem ℕ}
  {π s p : Fin n → ℤ} {root ρ ν : Fin n → Fin n} {L : Set (Fin n)}
  {α : Spin.Structure (Fin n)} {X : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {C : Form F (Fin n → F)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ι : Type*} {T : ι → ℝ}
open Packing Ordinary Recovery.Extract Substitute.Pool
variable {S : Selection r} {τ : Reprice.Task (Ordinary.Name m S) n} {b : Addr}
open Phys.Reader Skew.Hubs
variable {β : Spin.Structure (Fin n)} {f : Fin n → Fin n}
    {J : Set (Fin n)} {G : Fin n → FamilyOut F (Fin n)}
    {E : Matrix (Fin n) (Fin n) F} {l : ℤ} {v₀ : Fin n → F}
variable {mask : Mem Bool} {c : Fin n} {u u' : Fin n → Pile F} {w : ℕ}
namespace Bound

inductive Codes (x : Refill.File F) (mask : Mem Bool) :
    (Fin n → Pile F) → Fin n → Set (Fin n) → Prop
  | pair {u : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
      (flat : ∀ i ∈ L, (u i).2.1 = 0) (visible : ∀ i ∈ L, mask i.val ≠ true)
      (two : TwoAxes L) : Codes x mask u j L
  | virtual {u : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
      (flat : ∀ i ∈ L, (u i).2.1 = 0) (hidden : ∀ i ∈ L, mask i.val = true)
      (wide : ¬ TwoAxes L) (root : ∀ i ∈ L, x.root i.val = j.val) : Codes x mask u j L
  | post {u : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)} {k t : ℕ}
      (time : k < x.count) (head : j ∈ L)
      (pin : x.pin n (k+1) j = j)
      (area : ∀ i, Selected x n k i ↔ i ∈ L)
      (active : ∀ i ∈ L, 0 < (u i).2.1)
      (level : ∀ i ∈ L, (u i).2.1 = (x.pile n (k+1) i).2.1)
      (amount : ∀ i ∈ L, (u i).1 = t)
      (below : ∀ c, (childAt u L c).Nonempty → Codes x mask (Bands.lower u) c
        (childAt u L c)) : Codes x mask u j L

theorem Codes.change (v : Codes x mask u j L) (r : ∀ i ∈ L, Pile.Same (u i) (u' i)) :
    Codes x mask u' j L := by
  induction v generalizing u' with
  | pair y z a => exact .pair (fun _ t => (r _ t).height.symm.trans (y _ t)) z a
  | virtual y z a b => exact .virtual (fun _ t => (r _ t).height.symm.trans (y _ t)) z a b
  | @post u j L k t time head pin area active level amount _ ih =>
    refine .post time head pin area (fun _ h => (active _ h).trans_eq (r _ h).height)
      (fun _ h => (r _ h).height.symm.trans (level _ h))
      (fun _ h => (r _ h).len.symm.trans (amount _ h)) ?_
    intro c y
    have e : childAt u' L c = childAt u L c := by
      ext i
      exact and_congr_right fun h => by rw [← (r _ h).last (active _ h)]
    rw [e] at y ⊢
    exact ih c y (fun _ h => (r _ h.1).prev (active _ h.1))

def Coded (x : Refill.File F) (mask : Mem Bool) (o : ℕ) (α : Spin.Structure (Fin n)) :=
  ∀ i ∈ α.zone, Codes x mask (x.pile n o) (x.pin n o i) {k | α.together k i}

theorem Coded.merge (u : Coded x mask o α) (v : Coded x mask k β)
    (q : Disjoint α.zone β.zone) (z : (tag x n).Span o k β.zone) (t : o ≤ k) :
    Coded x mask k (.merge α β) := by
  rintro i (p|p)
  · have g : {w | (Spin.Structure.merge α β).together w i} = {w | α.together w i} := by
      ext w
      exact or_iff_left (fun y => Set.disjoint_left.mp q p (Spin.Structure.member y).2)
    have m : x.pin n k i = x.pin n o i := by
      simp only [File.pin,Refill.after z t (Set.disjoint_left.mp q p)]
    rw [g,m]
    refine (u _ p).change ?_
    intro j l
    rw [File.pile,File.pile,Refill.after z t (Set.disjoint_left.mp q (Spin.Structure.member l).1)]
    exact .refl _
  have g : {w | (Spin.Structure.merge α β).together w i} = {w | β.together w i} := by
    ext w
    exact or_iff_right (fun y => Set.disjoint_left.mp q.symm p (Spin.Structure.member y).2)
  rw [g]
  exact v _ p

/-! A push appends exactly one layer over the children already read from the postorder sequence. -/
theorem Coded.push (d : Coded x mask o α)
    {B' : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    (t : Tops x E root π p o α B P f G)
    (held : j ∈ α.zone)
    (entry : (tag x n).Known o α.zone π p s l j v₀ B') :
    Coded x mask (o+1) (.stretchBy l α) := by
  intro i h
  have e : {k | (Spin.Structure.stretchBy l α).together k i} = α.zone :=
    Set.ext fun _ => and_iff_left h
  have z (k : Fin n) (y : k ∈ α.zone) := (raised entry y (t.live y).price).pin
  have g (k : Fin n) (y : k ∈ α.zone) :
      (Pile.top (x.pile n (o+1) k)).2.1 = (f k).val := by
    rw [filled entry y (t.live y).head,Pile.top_add]
  rw [e,z _ h]
  refine .post (t:=l.toNat) entry.valid held (z _ held) entry.area ?_ (fun _ _ => rfl) ?_ ?_
  · intro k y
    rw [filled entry y (t.live y).head]
    exact Nat.succ_pos _
  · intro k y
    rw [filled entry y (t.live y).head]
    rfl

  rintro c ⟨a,u,r⟩
  rw [g _ u,Fin.val_inj] at r
  subst c
  have y : childAt (x.pile n (o+1)) α.zone (f a) = Reader.part f (f a) := by
    ext k
    constructor
    · rintro ⟨v,j⟩
      exact Fin.ext ((g _ v).symm.trans j)
    intro y
    have m := t.split.closed (t.split.inside _ u) y
    exact ⟨m,(g _ m).trans (congrArg Fin.val y)⟩
  have b := d _ u
  rw [(t.live u).pin,component_eq t.split u] at b
  rw [y]
  apply b.change
  intro k v
  have m := t.split.closed (t.split.inside _ u) v
  change Pile.Same _ (Pile.pop (x.pile n (o+1) k))
  rw [filled entry m (t.live m).head]
  exact Pile.previous ..

end Bound
end

/-! Every positive layer in a region of ordinary leaves has a recorded slot. -/
section
open Matrix Finset Skew Wedge Front Phys Refill Restitch
variable {F : Type} [Field F] [DecidableEq F] {n d o m a b : ℕ}
variable {x : File F} {r : Bool} {i j k : Fin n} {L J : Set (Fin n)}
  {p s π q t u : Fin n → ℤ} {l : ℤ} {v : Fin n → F}
  {root f g : Fin n → Fin n} {r₀ : Mem ℕ} {h h' : Fin n → Pile F}
  {C : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {P₀ P₁ Q₀ Q₁ : FamilyOut F (Fin n)}
  {A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α β : Spin.Structure (Fin n)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {G T R : Fin n → FamilyOut F (Fin n)}
open Reader
open Spin
open NR53.Wedge.Spin.Deferred
variable {ρ : Fin n → Fin n} {c c₁ c₂ : Upper (Fin n)}
variable {ν : Fin n → Fin n}
variable {mask : Mem Bool}
namespace Bound

theorem coded_real (q : Orders x r o α π p s P₀ A₀)
    (label : ∀ k, x.root k.val = (root k).val)
    (a : α.Pairs (localName root))
    (even : α.EvenFees π) (base : ∀ i ∈ α.zone, π i = x.table.2 i.val)
    (paint : ∀ i ∈ α.zone, s i = tones n x.rows i)
    (clean : (tag x n).Fresh o α.zone) (fits : FitsInside α A₀ C)
    (exposed : ∀ i ∈ α.zone, mask i.val ≠ true) :
    Coded x mask (o+α.nodes) α := by
  induction q with
  | void => exact fun _ m => m.elim
  | @pair o i j _ _ _ _ _ _ =>
    intro k m
    rw [show {z | (Spin.Structure.pair j i).together z k} = ({j,i} : Set (Fin n)) from
      Set.ext fun z => and_iff_left m]
    refine .pair ?_ exposed ⟨j,i,fun _ h => h⟩
    intro a v
    change (x.pile n o a).2.1 = 0
    rw [File.pile,before clean v]
    rfl
  | merge c d w h k =>
    have g := c.kept.taped.built
    have u := d.kept.taped.built
    obtain ⟨l,t⟩ := fits.join g.confined u.confined w
    have v := h a.1 even.1 (fun _ y => base _ (.inl y)) (fun _ y => paint _ (.inl y))
      (clean.sub Set.subset_union_left) l (fun _ y => exposed _ (.inl y))
    have z := k a.2 even.2 (fun _ y => base _ (.inr y)) (fun _ y => paint _ (.inr y))
      (clean.next w c.kept.taped.span) t (fun _ y => exposed _ (.inr y))
    rw [Structure.nodes,← Nat.add_assoc]
    exact v.merge z w d.kept.taped.span (Nat.le_add_right _ _)
  | raise c pos held allow legal off cross small range all entry data ih =>
    have d := c.kept.taped.built
    obtain ⟨f,G,t⟩ := local_placed c label a even base paint clean (fits.down d cross)
    have v := ih a even base paint clean (fits.down d cross) exposed
    rw [Structure.nodes,← Nat.add_assoc]
    exact v.push t held entry
  | adjust _ _ y v =>
    exact v a (even.congr (fun _ q => (y _ q).1.symm))
      (fun _ q => (y _ q).1.trans (base _ q)) (fun _ q => (y _ q).2.2.trans (paint _ q))
      clean fits exposed

end Bound
end

end NR53.Branched.Rescan.Period
