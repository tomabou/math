import NR53.WallOccurrence
import NR53.MinTable

/-! First containing cut after a lower bound. A missing owner is encoded by the number of cuts. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a
variable {H C D : Static.Wall n r N} {i j l : ℕ}
    {p q : Node n r N × Node n r N} {stock : Depot F}
local notation "δ₀" => UMP.Frozen.Chart.positivePart (Config.frozen (Reverse.setup s Z N) t a)
local notation "δ₁" => keptPairs s Z t a
local notation "sub₀" => cuts s Z t a
local notation "tr₀" => ds.map Step2.pivot

section

def trialOwner (w : Atlas F) (m : Mem ℕ) (lo x k : ℕ) :=
  let c := lookupIndex w m k x
  if lo ≤ c then c else countAt w

def home (w : Atlas F) (lo x : ℕ) :=
  leastTime (countAt w) w.1.1.1 (trialOwner w (addresses w) lo x)

namespace Ordered
variable (h : Ordered s Z t a ds w)

theorem home_ge (x : Node n r N) (lo j : ℕ) :
    j ≤ home w lo (HI.ident x) ↔ j ≤ countAt w ∧
      ∀ J : ↥(sub₀), lo ≤ h.index J → x ∈ J.val → j ≤ h.index J := by
  rw [home,least_iff]
  apply and_congr_right
  intro b
  constructor
  · intro p J l m
    have e := (h.occurrence_eq J _ x).mpr ⟨rfl,m⟩
    have a := (h.ready.grading.chart.birth _ J.property).1
    specialize p _ (a.trans_eq h.ready.grading.chart.height.symm)
    unfold trialOwner at p
    rw [occurrence] at e
    simpa only [e,ite_eq_left l] using p
  · intro p k _
    let v := occurrence w k (HI.ident x)
    change j ≤ if lo ≤ v then v else countAt w
    split
    · rename_i l
      by_cases u : v < countAt w
      · let J := h.names ⟨v,u⟩
        have e : h.index J = v := h.at_eq _
        exact (p J (l.trans e.ge) ((h.occurrence_eq J _ _).mp e.symm).2).trans_eq e
      · omega
    · exact b

theorem home_eq (x : Node n r N) (lo : ℕ) (J : ↥(sub₀)) :
    home w lo (HI.ident x) = h.index J ↔ lo ≤ h.index J ∧ x ∈ J.val ∧
      ∀ K : ↥(sub₀), lo ≤ h.index K → x ∈ K.val → h.index J ≤ h.index K := by
  constructor
  · intro e
    have m := ((h.home_ge x lo _).mp e.ge).2
    have l : ¬ h.index J + 1 ≤ home w lo (HI.ident x) := by omega
    rw [h.home_ge,and_iff_right (show h.index J + 1 ≤ countAt w from h.bound J)] at l
    push Not at l
    obtain ⟨K,b,v,r⟩ := l
    have s : h.index K = h.index J := le_antisymm (Nat.le_of_lt_succ r) (m K b v)
    have := h.index_inj s
    subst K
    exact ⟨b,v,m⟩
  · rintro ⟨b,v,m⟩
    exact le_antisymm (((h.home_ge x lo _).mp le_rfl).2 J b v)
      ((h.home_ge x lo _).mpr ⟨(h.bound J).le,m⟩)

end Ordered

end

/-! The next register containing the tip is exactly the parent. The first such register for a real axis is its direct wall. -/
section

def parentOf (w : Atlas F) (i : ℕ) :=
  home w (i+1) ((ticket w.1 (socket w i)).1-1)

namespace Ordered
variable (h : Ordered s Z t a ds w)

theorem shared (J K : ↥(sub₀)) (m : x ∈ J.val) (u : x ∈ K.val) :
    h.index J < h.index K ↔ J.val ⊂ K.val := by
  refine ⟨fun l => ?_,h.strict⟩
  have ne : J.val ≠ K.val := fun e => l.ne (congrArg h.index (Subtype.ext e))
  rcases h.external.tree _ J.property _ K.property _ m u with s|s
  · exact Finset.ssubset_iff_subset_ne.mpr ⟨s,ne⟩
  · exact (l.asymm (h.strict (Finset.ssubset_iff_subset_ne.mpr ⟨s,ne.symm⟩))).elim

theorem tip_key {J : ↥(sub₀)} (m : ExternalBuds.Split (δ₁) J.val p) :
    (ticket w.1 (h.key J)).1 - 1 = HI.ident p.1 := by
  have b : (ticket w.1 (HI.ident p.2)).1 = HI.ident p.1+1 :=
    (h.ready.grading.chart.view.log.pair _ (retained_iff_positive.mp m.1).1).1
  rw [h.split_key m,b,Nat.add_sub_cancel]

theorem parent (J K : ↥(sub₀)) :
    parentOf w (h.index K) = h.index J ↔ ExternalBuds.Child (δ₀) J.val K.val := by
  obtain ⟨p,m,_⟩ := h.split K
  change home w _ ((ticket w.1 (h.key K)).1-1) = _ ↔ _
  rw [h.tip_key m,h.home_eq]
  constructor
  · rintro ⟨l,u,g⟩
    refine ⟨K.property,(h.shared K J m.2.1 u).mp l,?_⟩
    intro L b e
    let W : ↥(sub₀) := ⟨L,b⟩
    have v : p.1 ∈ W.val := e.1 m.2.1
    have l := g W (h.strict e) v
    rcases l.eq_or_lt with z|z
    · exact (congrArg Subtype.val (h.index_inj z)).le
    · exact ((h.shared J W u v).mp z).1
  · intro c
    refine ⟨h.strict c.2.1,c.2.1.1 m.2.1,fun L l u => ?_⟩
    have b := c.2.2 _ L.property ((h.shared K L m.2.1 u).mp l)
    rcases eq_or_ssubset_of_subset b with e|e
    · exact (congrArg h.index (Subtype.ext e : J = L)).le
    · exact (h.strict e).le

theorem direct (J : ↥(sub₀)) (x : Node n r N) :
    home w 0 (HI.ident x) = h.index J ↔
    x ∈ J.val ∧ ∀ K, ExternalBuds.Child (δ₀) J.val K → x ∉ K := by
  rw [h.home_eq,and_iff_right (Nat.zero_le _)]
  refine and_congr_right (fun m => ⟨?_,?_⟩)
  · intro g K c u
    exact (h.strict (J := ⟨K,c.1⟩) (K := J) c.2.1).not_ge (g ⟨K,c.1⟩ (Nat.zero_le _) u)
  · intro g L _ v
    by_contra! b
    obtain ⟨K,c,e⟩ := h.external.child_over J.property L.property ((h.shared L J v m).mp b)
    exact g K c (e v)

end Ordered

end

end NR53.Ladder.Wall
