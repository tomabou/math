import NR53.HarrierCharge
import NR53.FlowPickSparse
import NR53.SparseValuesPhases

/-! Convert a possibly repeated list of zero-based candidates to the exact, sorted set of positive physical Timeline.Track.addresses. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Pulse.Journal EchoCheck
variable {c₇ : PriceIndex} {p₇ : PriceClock} {ζ₇ : Held.Frame F} {σ₇ : Stream.Stamp}
  {I : Type*} {T : I → ℝ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
  {δ₈ : ℕ} {z₁ : Ids} {f₁ : Mem F}
open Phys.Uncut.Timeline.Track SparseKeys
variable {Y Z : Type} {d₉ : Ids} {θ : Finset ℕ} {χ : Fin n → Prop}
  {a₉ : X} {test₉ : X → ℕ → Bool} {read₉ : X → ℕ → Y}
  {zero₉ : Y} {fb₉ : Mem Y}

def keptSites (n : ℕ) (d : Ids) (g : ℕ → Bool) : Finset ℕ :=
  ((Finset.range d.1).filter fun k => d.2 k < n ∧ g (d.2 k) = true).image
    (fun k => d.2 k + 1)

theorem keptSites_iff {g : ℕ → Bool} :
    j ∈ keptSites n d₉ g ↔ ∃ i : Fin n, occurs d₉ i.val ∧ g i.val = true ∧ i.val+1 = j := by
  rw [keptSites,mem_image]
  constructor
  · rintro ⟨k,v,t⟩
    obtain ⟨r,l,h⟩ := mem_filter.mp v
    exact ⟨⟨_,l⟩,⟨k,mem_range.mp r,rfl⟩,h,t⟩
  rintro ⟨i,⟨k,l,r⟩,v,t⟩
  exact ⟨k,mem_filter.mpr ⟨mem_range.mpr l,r.symm ▸ i.isLt,by rwa [r]⟩,by rwa [r]⟩

theorem keptSites_card (n : ℕ) (d : Ids) (g : ℕ → Bool) : (keptSites n d g).card ≤ d.1 :=
  card_image_le.trans ((card_filter_le ..).trans (card_range _).le)

theorem keptSites_exact {g : ℕ → Bool} (a : ∀ i : Fin n, χ i → occurs d₉ i.val)
    (b : ∀ i : Fin n, occurs d₉ i.val → (g i.val = true ↔ χ i))
    (u : ∀ j, j ∈ θ ↔ ∃ i : Fin n, χ i ∧ i.val+1 = j) :
    keptSites n d₉ g = θ := by
  ext j
  rw [u,keptSites_iff]
  exact ⟨fun ⟨i,s,h,v⟩ => ⟨i,(b i s).mp h,v⟩,
    fun ⟨i,h,v⟩ => ⟨i,a i h,(b i (a i h)).mpr h,v⟩⟩

abbrev Stubs (X : Type) := (ℕ × Ids) × X

def packSites (zero : Y) (test : X → ℕ → Bool) (read : X → ℕ → Y) (x : Stubs X) :=
  let e := Timeline.Track.addresses (keptSites x.1.1 x.1.2 (test x.2))
  (e,tab zero e.1 (fun j => read x.2 (e.2 j - 1)))

theorem packSites_exact (a : ∀ i : Fin n, χ i → occurs d₉ i.val)
    (b : ∀ i : Fin n, occurs d₉ i.val → (test₉ a₉ i.val = true ↔ χ i))
    (u : ∀ j, j ∈ θ ↔ ∃ i : Fin n, χ i ∧ i.val+1 = j)
    (l : ∀ i : Fin n, χ i → read₉ a₉ i.val = fb₉ (i.val+1)) :
    packSites zero₉ test₉ read₉ ((n,d₉),a₉) =
      (Timeline.Track.addresses θ,contents zero₉ (Timeline.Track.addresses θ) fb₉) := by
  unfold packSites
  dsimp only
  rw [keptSites_exact a b u]
  congr 1
  funext j
  by_cases t : j < θ.card
  · obtain ⟨i,hi,p⟩ := (u _).mp (point_mem 0 t)
    change tab _ θ.card _ j = tab _ θ.card _ j
    rw [tab_in _ _ t,tab_in _ _ t]
    simp only [Timeline.Track.addresses,← p,Nat.add_sub_cancel]
    exact l i hi
  exact (tab_out _ _ (le_of_not_gt t)).trans (tab_out _ _ (le_of_not_gt t)).symm

/-! Pay for filtering and ordering candidate keys, then for gathering one scalar or one offset per retained key. -/
def spotKey (x : Stubs X × ℕ) := x.1.1.2.2 x.2

def spotGate (g : X → ℕ → Bool) (x : Stubs X × ℕ) :=
  decide (spotKey x < x.1.1.1) && g x.1.2 (spotKey x)

theorem paid_keptSites (x : I → Stubs X)
    (a : Fixed F (fun z : X × ℕ => test₉ z.1 z.2))
    (h : Budget T) (l : ∀ i, (sortCost ((x i).1.1+1) (x i).1.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => Timeline.Track.addresses (keptSites (x i).1.1 (x i).1.2 (test₉ (x i).2))) T := by
  have k : Fixed F (spotKey (X:=X)) := Fixed.left.fst.snd.snd.get Fixed.right
  have g : Fixed F (spotGate test₉) :=
    (k.lt Fixed.left.fst.fst).both ((Fixed.left.snd.pair k).seq a)
  apply Select.sparse Fixed.left.snd.fst (Fixed.left.fst.inc (.num 1)) (k.inc (.num 1)) g h l
  · intro i j v
    obtain ⟨q,_,_,rfl⟩ := keptSites_iff.mp v
    exact Nat.succ_lt_succ q.isLt
  intro i j
  simp only [keptSites,mem_image,mem_filter,mem_range,spotGate,spotKey,Bool.and_eq_true,and_assoc]
  constructor
  · exact fun ⟨j,l,b,v,u⟩ => ⟨j,l,decide_eq_true b,v,u⟩
  exact fun ⟨j,l,b,v,u⟩ => ⟨j,l,of_decide_eq_true b,v,u⟩

theorem paid_packSites (x : I → Stubs X) (b : Fixed F (fun _ : Stubs X × Series => zero₉))
    (a : Fixed F (fun z : X × ℕ => test₉ z.1 z.2))
    (r : Fixed F (fun z : X × ℕ => read₉ z.1 z.2))
    (h : Budget T) (l : ∀ i, (sortCost ((x i).1.1+1) (x i).1.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => packSites zero₉ test₉ read₉ (x i)) T := by
  have p := paid_keptSites x a h l
  let e := fun i => Timeline.Track.addresses (keptSites (x i).1.1 (x i).1.2 (test₉ (x i).2))
  have w (i) : ((e i).1:ℝ) ≤ T i := by
    apply LE.le.trans _ (l i)
    exact Nat.cast_le.mpr ((keptSites_card ..).trans
      ((Nat.le_add_right _ 2).trans (SparseKeys.cost_min ..)))
  refine p.pair ((Paid.input.pair p).seq ?_)
  have v : Fixed F (fun z : (Stubs X × Series) × ℕ =>
      read₉ z.1.1.2 (z.1.2.2 z.2 - 1)) :=
    (Fixed.left.fst.snd.pair ((Fixed.left.snd.snd.get Fixed.right).dec (.num 1))).seq r
  exact Fixed.right.fst.payTab b v (fun i => (x i,e i)) h w

end NR53.Front.Look.ScanEnv
