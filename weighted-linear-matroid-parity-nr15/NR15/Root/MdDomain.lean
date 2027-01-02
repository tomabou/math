import NR15.Root.MdTrial
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo
open NR15.Root.Pivot
open NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ₀ : ℝ}
  {n h t m j d d₀ i l k : ℕ} {T : ι → ℝ} {N H a b₀ M₀ Q₀ e₀ : ℕ} [NeZero n]
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR15.Tier.Track NR15.Root.Weave NR53.Branched.Restitch
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Postorder

variable {z : Shelf F} {v ω : Mem Bool}


open NR15.Root.Slice NR15.Root.Mid NR15.Root.Weave NR15.Root.Needles
open NR53.Postorder.Split NR53.Repair.Actual NR53.Wedge.Spin.Deferred.Nested.Cut
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {G : Grid F} {Y : List (Fin n)}
  {r₁ : Fin n → Fin n} {Q₁ : FamilyOut F (Fin n)}
  {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C B : Form F (Fin n → F)} {q : Fin n → ℤ}

open NR53.Recovery NR53.Recovery.Book.Double NR53.Recovery.Mid.Fir NR53.Recovery.Mid.Fir.Fast
open NR53.Recovery.Mid.Fir.Fast.Segments NR53.Contacts NR53.Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {pin : Fin n → Fin n} {R : ℕ} {ξ : Mem ℕ} {live : Mem Bool}

open NR53.Phys.Recording
open scoped symmDiff
variable {p m₀ : ℕ} {S₀ S S' : Selection m₀} {J : Selection p}
  {sub : S ⊆ S₀} {a₀ : Branched.Layout p S n}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {dist : Prices m₀ h} {A' : Mat F m₀ p} {w₀ : Fin p → ℤ}
  {δ : ℤ} {η : Fin n → ℤ}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {i₀ : Fin n}

structure Seats (t : Reprice.Task (Ordinary.Name p S₀) n) (S : Selection m₀)
    (c : Upper (Fin n)) (s : Fin n → Bool) : Prop where
  sub : S ⊆ S₀
  cover : c.zone = Set.range (Branched.layout t).leg
  color : ∀ j : ↥S₀, s (t.fst (.inr j)) = true ↔ j.val ∈ S
  blank : ∀ j : ↥S₀, s (t.snd (.inr j)) = false

def remaining (c : Upper (Fin n)) (s : Fin n → Bool) :=
  {i | i ∈ c.zone ∨ s i = true}

def address (c : Upper (Fin n)) (r : Fin n → Fin n)
    (t : Reprice.Task (Ordinary.Name p S₀) n) (i : Fin n) :=
  if i ∈ c.zone then r i else t.snd (t.name i)

namespace Seats
variable (u₀ : Seats t₀ S c s)
include u₀

theorem left (j : ↥S₀) : t₀.fst (.inr j) ∉ c.zone := by
  rw [u₀.cover]
  rintro ⟨a,e⟩
  cases t₀.place.injective e

theorem right (j : ↥S₀) : t₀.snd (.inr j) ∉ c.zone := by
  rw [u₀.cover]
  rintro ⟨a,e⟩
  cases t₀.place.injective e

theorem label (y : i₀ ∉ c.zone) :
    ∃ j : ↥S₀, t₀.name i₀ = .inr j := by
  obtain ⟨⟨j,b⟩,rfl⟩ := t₀.place.surjective i₀
  cases j with
  | inl j => exact (y (by rw [u₀.cover];exact ⟨(j,b),rfl⟩)).elim
  | inr j => exact ⟨j,by simp [Reprice.Task.name]⟩

theorem visible (y : i₀ ∉ c.zone) (w : s i₀ = true) :
    ∃ j : ↥S, ((layout t₀).restrict u₀.sub).unit j = i₀ := by
  obtain ⟨j,t⟩ := u₀.label y
  rcases t₀.pairs _ t with rfl|rfl
  · exact ⟨⟨j.val,(u₀.color j).mp w⟩,rfl⟩
  rw [u₀.blank j] at w
  contradiction

theorem alive (j : ↥S) :
    ((layout t₀).restrict u₀.sub).unit j ∈ remaining c s :=
  Or.inr ((u₀.color _).mpr j.property)

theorem tips (r : Fin n → Fin n) : Outside c.zone s (address c r t₀) := by
  have hd (i) (h : i ∉ c.zone) : address c r t₀ i = t₀.snd (t₀.name i) := ite_eq_right h
  have outside (i) (h : i ∉ c.zone) : address c r t₀ i ∉ c.zone := by
    obtain ⟨j,t⟩ := u₀.label h
    rw [hd i h,t]
    exact u₀.right j
  refine ⟨outside,?_,?_,?_⟩
  · intro i h
    rw [hd _ (outside i h),hd i h,t₀.right]
  · intro j h m
    obtain ⟨u,x⟩ := u₀.label h
    have a : t₀.snd (.inr u) = j := by rw [← x,← hd j h,m]
    have p := u₀.left u
    refine ⟨_,p,?_,?_,?_⟩
    · rw [hd _ p,t₀.left,a]
    · exact (t₀.diff _).trans_eq a
    intro k h v
    rw [hd k h,← a] at v
    exact (t₀.pairs k (show t₀.name k = .inr u by simpa using congrArg t₀.name v)).symm.imp
      (fun g => g.trans a) id
  intro i h y
  obtain ⟨j,rfl⟩ := u₀.visible h y
  let k : ↥S₀ := ⟨j.val,u₀.sub j.property⟩
  rw [hd _ h]
  change t₀.snd (t₀.name (t₀.fst (.inr k))) ≠ t₀.fst (.inr k)
  rw [t₀.left]
  exact (t₀.diff _).symm

def leave (t₀ : Reprice.Task (Ordinary.Name p S₀) n) (sub : S ⊆ S₀) (W : List (Fin n)) :=
  S.filter (fun i => ∀ h : i ∈ S, ((layout t₀).restrict sub).unit ⟨i,h⟩ ∉ W)

theorem gone (out : ∀ i ∈ W, i ∉ c.zone ∧ s i = true) :
    let a := (layout t₀).restrict u₀.sub
    let T := leave t₀ u₀.sub W
    T ⊆ S ∧ ∀ i, i ∈ W ↔ i ∈ a.cuts T := by
  let a := (layout t₀).restrict u₀.sub
  refine ⟨filter_subset ..,fun i => Iff.trans ?_ a.single.symm⟩
  constructor
  · intro y
    obtain ⟨j,e⟩ := u₀.visible (out i y).1 (out i y).2
    exact ⟨j,fun t => (mem_filter.mp t).2 j.property (e.symm ▸ y),e⟩
  rintro ⟨j,w,rfl⟩
  by_contra e
  exact w (mem_filter.mpr ⟨j.property,fun _ => e⟩)

theorem count (out : ∀ i ∈ W, i ∉ c.zone ∧ s i = true) (h : W.Nodup) :
    (leave t₀ u₀.sub W).card + W.length = S.card := by
  let a := (layout t₀).restrict u₀.sub
  let T := leave t₀ u₀.sub W
  have g := u₀.gone out
  have w : W.toFinset = a.removed T := by
    ext i
    rw [List.mem_toFinset,g.2]
    exact mem_toList
  have c : (a.removed T).card = (S \ T).card := by
    rw [Branched.Layout.removed,card_image_of_injective _ a.inj]
    let f := fun j : ↥S => j.val
    rw [← card_image_of_injective _ (show Function.Injective f from Subtype.val_injective)]
    congr 1
    ext i
    simp [f,and_comm]
  have p := card_sdiff_add_card_eq_card g.1
  rw [← List.toFinset_card_of_nodup h,w,c,Nat.add_comm]
  exact p

theorem next (out : ∀ i ∈ W, i ∉ c.zone ∧ s i = true) (ins : ∀ i ∈ Z, i ∈ c.zone) :
    Seats t₀ (leave t₀ u₀.sub W) c (switched s (Z++W)) := by
  have off (i) (h : i ∉ c.zone) : i ∉ Z := fun y => h (ins i y)
  refine ⟨(u₀.gone out).1.trans u₀.sub,u₀.cover,?_,?_⟩
  · intro j
    by_cases q : t₀.fst (.inr j) ∈ W
    · have e := (out _ q).2
      have w := (u₀.color _).mp e
      have t : j.val ∉ leave t₀ u₀.sub W := fun h => (mem_filter.mp h).2 w q
      simp [switched,off _ (u₀.left j),q,e,t]
    have r : j.val ∈ leave t₀ u₀.sub W ↔ j.val ∈ S :=
      ⟨fun z => (mem_filter.mp z).1,fun z => mem_filter.mpr ⟨z,fun _ => q⟩⟩
    simp only [switched,List.mem_append,off _ (u₀.left j),q,false_or,ite_false,r,u₀.color]
  intro j
  have q : t₀.snd (.inr j) ∉ W := fun h => by
    have := (out _ h).2
    rw [u₀.blank] at this
    contradiction
  simp [switched,off _ (u₀.right j),q,u₀.blank]
end Seats

def ids (z : Shelf F) (live : Mem Bool) (names : Mem ℕ) :=
  tab 0 z.width fun i => if live i then z.owner i else names i

theorem interface (g : Seats t₀ S c s)
    (u : Shelf.Ok z c r ρ π τ s Q A₀ A)
    (liveAt : ∀ i : Fin n, live i.val = true ↔ i ∈ c.zone)
    (flags : ∀ i : Fin n, ξ i.val = (t₀.snd (t₀.name i)).val)
    (ext : ∀ i ∉ c.zone, τ i = π i) :
    Interface n z c r s π τ (ids z live ξ) live := by
  refine ⟨⟨address c r t₀,?_,fun _ h => ite_eq_left h,g.tips _⟩,ext,liveAt⟩
  intro i
  rw [ids,tab_in _ _ (i.isLt.trans_eq u.width.symm)]
  by_cases h : i ∈ c.zone
  · rw [ite_eq_left ((liveAt i).mpr h),u.names,address,ite_eq_left h]
  rw [ite_eq_right (mt (liveAt i).mp h),flags,address,ite_eq_right h]

end NR15.Root.Solo
