import NR53.IbisSource
import NR53.PiperInput

/-! The exact complement of the candidate child in physical indices, valid on either branch of the program. -/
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
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable {a₀ b₀ v₀ v₁ : Delayed.Desk F w.peel.Tops (Fin n)}
  {axis root d h₀ : Fin n} {names : Mem ℕ} {r₀ : Fin n → F} {N : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
variable {extras : Mem Recall.Label} {order : RankMap} {old : Mem ℕ}
open OrderTree.Log.Renew
variable {b₁ b₂ : ℕ} {g₁ : Mem ℕ} {i' : Fin n}
variable {src : Ids} {i₀ i₁ : Fin n}
open Skew.Hubs.Strand
variable {B₀ : ℕ} {b₂' : Fin n → Fin n}
variable {tips : Mem ℕ} {roots : Ids} {stops : ℕ}
open Reserve.Strand
variable {D₀ D₁ : Reserve.Index} {d : Reserve.Shelf} {A : Finset (Fin n)}
  {f : Fin n → Fin n} {b₃ : Mem ℕ} {tables : Reserve.Strand.Routes}
variable {index : Reserve.Strand.Register} {A₁ : Finset (Fin n)} {f₁ : Fin n → Fin n}
variable {a₃ : Filing} {f₂ : Mem ℕ}
variable {top baseKey : Mem ℕ} {lit : Reserve.Index} {raw : Mem (Pile F)}
  {a₄ : Filing} {k₄ : ℕ} {j₀ : Fin n}
open Phys.Uncut Phys.Reader.Collect
variable {a₅ : Filing} {ζ : Pocket F} {M' D' E' : ℕ} {h : Opening c tips roots}
variable {side₀ : Bool} {g₂ : ℕ} {W : Mem ℕ} {i₂ : Fin n} {l₀ : ℕ}
variable {u₄ : Bundle.Directory} {g₄ : Log.Book} {side₁ : Bool} {B₄ : Finset (Fin n)}
  {t₇ : Filing} {handle : Reserve.Shelf}
variable {u₈ : SortedSides} {u₉ : SortedSides} {s₇ : Reserve.Shelf}
variable {k₅ k₆ k₇ M₀ M₁ M₂ i₄ : ℕ} {z₀ : Layers} {b₈ : SplitState}
variable {ρ₁ ρ₂ : Fin n → ℕ} {p₁ p₂ : Mem ℕ} {q₁ q₂ : Mem ℕ} {k₈ : Fin n}
  {j₁ j₂ : Fin n} {v₈ : Reserve.Shelf}
open Reserve.Borders
variable {x₀ : Cabinet F} {D₆ : ℕ} {i₆ j₆ k₆ : Fin n}
  {b₆ : Borders.Task F} {f₆ : Fin n → Fin n} {A₆ : Finset (Fin n)}
  {z₆ : Reserve.Shelf}
variable {a₆ : Kit F} {D₇ : ℕ} {o₆ : InOrder w x₀ D₆ a₆}

theorem InOrder.rest_hit (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots)
    (u : j₆ ∈ w.groupOf i) (e : Borders.large (a₆,i.val) → j₆.val < x₀.1.1.1.1.1.2) (k : ℕ) :
    hit (Borders.rest (a₆,i.val) j₆.val) k ↔
      hit (Borders.whole (a₆,i.val)) k ∧ Borders.kept ((a₆,i.val),j₆.val) k ≠ true := by
  unfold Borders.rest
  split
  next b =>
    rw [Borders.collect_hit r.arranged (r.parent_suffix h b) (r.child_suffix h u (e b)),r.room]
    rw [← and_assoc]
    apply and_congr_left
    intro _
    simp only [Borders.whole,Borders.owner,decide_eq_true_eq,r.index.sync.members]
  rw [clear_gather]
  exact and_congr Iff.rfl (by cases Borders.kept ((a₆,i.val),j₆.val) k <;> decide)

theorem InOrder.difference (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots)
    (u : j₆ ∈ w.groupOf i) (e : Borders.large (a₆,i.val) → j₆.val < x₀.1.1.1.1.1.2) :
    ListsAxes (Borders.rest (a₆,i.val) j₆.val) (groupSet w i \ childSet w j₆) := by
  refine ⟨rest_exact ..,?_⟩
  ext k
  rw [← Cue.occurs_iff,axes,mem_image]
  change hit (Borders.rest _ _) k ↔ _
  rw [r.rest_hit h u e,(r.whole_group h).hit_iff]
  constructor
  · rintro ⟨⟨j,a,rfl⟩,t⟩
    exact ⟨j,mem_sdiff.mpr ⟨a,fun v => t ((r.kept_iff h u j).mpr (ibis_child.mp v))⟩,rfl⟩
  rintro ⟨j,a,rfl⟩
  obtain ⟨a,t⟩ := mem_sdiff.mp a
  exact ⟨⟨j,a,rfl⟩,fun v => t (ibis_child.mpr ((r.kept_iff h u j).mp v))⟩

/-! Strict majorities and the flag are constant on a child. The comparison rule forces each maximum to lie inside any strict majority. -/
theorem major_along (u : j₆ ∈ w.splitOf i) : w.major j₆ ↔ w.major i := by
  have e : w.peel.pin j₆ = w.peel.pin i := u
  have d : w.guide.stage.pin j₆ = w.guide.stage.pin i :=
    congrArg Subtype.val (w.within_group u)
  simp only [major,widthAt,d,e]

theorem mark_major (a : i ∈ w.openingRoots) (l : j₆ ∈ w.groupOf i) :
    flagsAt x n j₆.val = true ↔ ¬w.major j₆ := by
  have b : w.opening (w.parts.ofAxis j₆) :=
    Eq.symm (show w.parts.ofAxis j₆ = w.parts.ofAxis i from l) ▸ (root_open a).1
  rw [w.flags_iff,w.shortening _ b,major,not_lt]
  simp

theorem main_of_max (o : w.Conforms baseKey) (a : i ∈ w.openingRoots)
    (l : j₆ ∈ w.groupOf i) (q : k₆ ∈ w.groupOf i)
    (e : w.major j₆) (t : baseKey j₆.val ≤ baseKey k₆.val) :
    w.peel.pin j₆ = w.peel.pin k₆ := by
  change w.parts.ofAxis j₆ = w.parts.ofAxis i at l
  change w.parts.ofAxis k₆ = w.parts.ofAxis i at q
  exact o.last _ _ (l.symm ▸ (root_open a).1) (l.trans q.symm) e t

theorem mark_sub (o : w.Conforms baseKey) (a : i ∈ w.openingRoots)
    (l : j₆ ∈ w.groupOf i) (q : k₆ ∈ w.groupOf i) (e : w.major k₆) :
    flagsAt x n j₆.val = true ↔ j₆ ∉ w.splitOf k₆ := by
  rw [mark_major a l]
  constructor
  · exact fun y u => y ((major_along u).mpr e)
  intro u z
  rcases le_total (baseKey j₆.val) (baseKey k₆.val) with t|t
  · exact u (main_of_max o a l q z t)
  exact u (main_of_max o a q l e t).symm

/-! A representative is found by a row-only scan when the list is long. The direct maximum needs no row hypothesis. -/
theorem InOrder.maximizer (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots) :
    ∃ j ∈ w.groupOf i, Borders.maximum (a₆,i.val) = j.val ∧
      ∀ k ∈ w.groupOf i, a₆.2.2.2 k.val ≤ a₆.2.2.2 j.val := by
  have e := r.whole_group h
  have z : i ∈ groupSet w i := in_group.mpr rfl
  have l := (Borders.max_top (z:=(a₆,i.val)) ((e.has i).mpr z)).1
  obtain ⟨j,g,t⟩ := (e.hit_iff _).mp l
  refine ⟨j,in_group.mp g,t.symm,fun k q => ?_⟩
  rw [t]
  exact (Borders.max_top (z:=(a₆,i.val)) ((e.has k).mpr (in_group.mpr q))).2

theorem InOrder.row_best (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots)
    (b : Borders.large (a₆,i.val)) :
    ∃ j ∈ w.groupOf i, Borders.trial (a₆,i.val) = j.val ∧ j.val < x₀.1.1.1.1.1.2 ∧
      ∀ k ∈ w.groupOf i, k.val < x₀.1.1.1.1.1.2 → a₆.2.2.2 k.val ≤ a₆.2.2.2 j.val := by
  obtain ⟨k,q,l⟩ := r.some_row h b
  have e (j : Fin n) (v : j ∈ w.groupOf i) (y : j.val < x₀.1.1.1.1.1.2) :=
    trial_top (z:=(a₆,i.val)) (i:=j.val) (show j.val < a₆.1.1 by rwa [r.count])
      ((r.own h _).mpr v)
  obtain ⟨t,y,_⟩ := e k q l
  have u : Borders.trial (a₆,i.val) < x₀.1.1.1.1.1.2 := t.trans_eq r.count
  let j : Fin n := ⟨_,u.trans_le r.fits⟩
  exact ⟨j,(r.own h _).mp y,rfl,u,fun k s w => (e _ s w).2.2⟩

/-! No strict majority can be missed. This uses conformity of scalar priorities, without assuming that the parent pivot stays fixed. -/
structure MajorPick (w : Look R x P) (x₀ : Cabinet F) (a : Kit F) (i k : Fin n) : Prop where
  mem : k ∈ w.groupOf i
  key : Borders.candidate (a,i.val) = k.val
  row : Borders.large (a,i.val) → k.val < x₀.1.1.1.1.1.2
  major : ∀ j ∈ w.groupOf i, w.major j → w.peel.pin j = w.peel.pin k

theorem InOrder.chosen (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots) :
    ∃ k : Fin n, MajorPick w x₀ a₆ i k := by
  by_cases b : Borders.large (a₆,i.val)
  · obtain ⟨q,s,t,z,l⟩ := r.row_best h b
    refine ⟨q,s,(ite_eq_left b).trans t,fun _ => z,fun j u m => ?_⟩
    obtain ⟨k,c,e⟩ := r.major_row h b u m
    have g : k ∈ w.groupOf i := Eq.trans (w.within_group c) u
    have a : w.peel.pin k = w.peel.pin j := c
    exact a.symm.trans (main_of_max r.order h g s ((major_along c).mpr m) (l k g e))
  obtain ⟨q,s,t,l⟩ := r.maximizer h
  exact ⟨q,s,(ite_eq_right b).trans t,fun z => (b z).elim,
    fun j u m => main_of_max r.order h u s m (l j u)⟩

/-! The size of the listed complement decides whether the candidate child has strictly more than half of the old axes. -/
theorem InOrder.away_axes (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots)
    (g : MajorPick w x₀ a₆ i k₆) :
    ListsAxes (Borders.away (a₆,i.val)) (groupSet w i \ childSet w k₆) := by
  rw [Borders.away,g.key]
  exact r.difference h g.mem g.row

theorem InOrder.fit (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots) :
    Borders.Fit (a₆,i.val) := by
  obtain ⟨k,g⟩ := r.chosen h
  refine ⟨r.arranged,r.parent_suffix h,fun b => ?_,?_⟩
  · rw [g.key]
    exact r.child_suffix h g.mem (g.row b)
  rw [(r.away_axes h g).length,(r.whole_group h).length]
  exact card_le_card sdiff_subset

theorem InOrder.fewer_iff (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots)
    (g : MajorPick w x₀ a₆ i k₆) :
    Borders.fewer (a₆,i.val) ↔ w.major k₆ := by
  have e : groupSet w i = groupSet w k₆ := by
    have l : w.guide.stage.pin k₆ = w.guide.stage.pin i := congrArg Subtype.val g.mem
    simp only [groupSet,l]
  rw [Borders.fewer,(r.away_axes h g).length,(r.whole_group h).length,e,
    card_sdiff_of_subset (split_sub w k₆)]
  change 2*((groupSet w k₆).card - (childSet w k₆).card) < (groupSet w k₆).card ↔
    (groupSet w k₆).card < 2*(childSet w k₆).card
  have := card_le_card (split_sub w k₆)
  omega

/-! The comparison rule implies the dichotomy used by the output code. -/
def smallSet (w : Look R x P) (i : Fin n) :=
  (groupSet w i).filter fun j => flagsAt x n j.val = true

theorem MajorPick.no_major (g : MajorPick w x₀ a₆ i k₆) (h : i ∈ w.openingRoots)
    (t : ¬ w.major k₆) : smallSet w i = groupSet w i := by
  apply filter_true_of_mem
  intro j u
  have y := in_group.mp u
  rw [mark_major h y]
  intro z
  exact t ((major_along (i:=k₆) (j₆:=j) (w:=w) (g.major j y z)).mp z)

theorem MajorPick.flagged (g : MajorPick w x₀ a₆ i k₆) (r : InOrder w x₀ D₆ a₆)
    (h : i ∈ w.openingRoots) (t : w.major k₆) :
    smallSet w i = groupSet w i \ childSet w k₆ := by
  ext j
  rw [smallSet,mem_filter,mem_sdiff,ibis_child]
  exact and_congr_right (fun e => mark_sub r.order h (in_group.mp e) g.mem t)

def HighChild (w : Look R x P) (a : Kit F) (i : Fin n) (k : ℕ) :=
  ∃ j ∈ w.groupOf i, k = (w.childHub j).val ∧
    ∀ l ∈ w.groupOf i, a.2.2.2 l.val ≤ a.2.2.2 j.val

theorem InOrder.high_max (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots) :
    HighChild w a₆ i (Borders.child (a₆,i.val) (Borders.maximum (a₆,i.val))) := by
  obtain ⟨j,u,t,q⟩ := r.maximizer h
  rw [t]
  exact ⟨j,u,r.pin_read h u,q⟩

theorem InOrder.high_chosen (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots)
    (g : MajorPick w x₀ a₆ i k₆) (v : w.major k₆) :
    HighChild w a₆ i (Borders.child (a₆,i.val) (Borders.candidate (a₆,i.val))) := by
  obtain ⟨j,u,t,q⟩ := r.maximizer h
  rw [g.key,r.pin_read h g.mem,main_of_max r.order h g.mem u v (q _ g.mem)]
  exact ⟨j,u,rfl,q⟩

/-! The two results of one physical query have exactly the target meanings, including the case of an exact half. -/
theorem InOrder.answer (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots) :
    HighChild w a₆ i (Borders.result (a₆,i.val)).1 ∧
      ListsAxes (Borders.result (a₆,i.val)).2 (smallSet w i) := by
  obtain ⟨k,g⟩ := r.chosen h
  rw [Borders.result]
  split
  next p =>
    have u := (r.fewer_iff h g).mp p
    rw [g.flagged r h u]
    exact ⟨r.high_chosen h g u,r.away_axes h g⟩
  next p =>
    rw [g.no_major h (mt (r.fewer_iff h g).mpr p)]
    exact ⟨r.high_max h,r.whole_group h⟩

def prompt (n m : ℕ) := m+(m+m+1)*logFactor n+5

theorem InOrder.price_eq (r : InOrder w x₀ D₆ a₆) (h : i ∈ w.openingRoots) :
    Borders.price (a₆,i.val) = prompt n x.1.1.1.1.1.2 + (smallSet w i).card := by
  rw [Borders.price,(r.answer h).2.length]
  change a₆.1.1 + a₆.1.2.1.2 * logFactor a₆.1.2.1.1 + (smallSet w i).card + 5 = _
  rw [r.directory,r.count]
  simp only [Borders.directory,BranchOrder.chart,r.rows,prompt]
  omega

end NR53.Front.Look.ScanEnv
