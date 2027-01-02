import NR15.Root.MdSortEval
import NR15.Tier.ArPaid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Slice
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u v r z x y : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}
local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ
variable {χ : Fin n → Bool} {pick : ℕ → Prop} {L : Layers}
local notation "fin" => Runs.tip D
local notation "src" => block L
local notation "lo₀" => start L
local notation "hi₀" => stop L


structure ProperAt (n : ℕ) [NeZero n] (χ : Fin n → Bool) (κ : Replace.Packet F)
    (k : ℕ) : Prop where
  addr : (κ.2.1.2 k).1 = (Old.pin n κ k).val
  pivot : Old.pin n κ k ∈ Old.area n κ k
  diag : Old.delta n κ k (Old.pin n κ k) = 0
  inside : ∀ i, Old.delta n κ k i ≠ 0 → i ∈ Old.area n κ k
  color : ∀ i, Old.delta n κ k i ≠ 0 → χ i = χ (Old.pin n κ k)

structure Raw (n : ℕ) [NeZero n] (χ : Fin n → Bool) (κ : Replace.Packet F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) : Prop where
  tape : Match.Straight n χ κ
  sound : Splice.Sound n (κ,D,p₀)

namespace Raw
variable (h : Raw n χ κ D p₀)
include h

theorem ordered : Orderly n κ := h.tape.ordered

theorem proper (e : k < κ.1) : ProperAt n χ κ k :=
  ⟨h.tape.addr _ e,h.tape.pivot _ e,h.tape.diag _ e,h.tape.inside _ e,h.tape.color _ e⟩

theorem blocks : Runs.Blocks κ.1 (point κ) D := h.sound.blocks

theorem axis (b₀ : k < κ.1) : point κ k = (tip k).val := (h.proper b₀).addr

theorem nested (a₀ : k ≤ l) (b₀ : l < κ.1) (u₀ : i ∈ zone k)
    (w₀ : i ∈ zone l) : zone k ⊆ zone l := by
  rcases a₀.eq_or_lt with rfl|u
  · exact subset_rfl
  exact (h.ordered.monotone k l u b₀).resolve_right
    fun r => Set.disjoint_left.mp r w₀ u₀

theorem constant (a₀ : t < D.1) (s : cut D t ≤ k) (e : k < cut D (t+1)) :
    tip k = tip (fin t) := by
  have u := h.blocks.same _ a₀ k s e
  rw [h.axis (e.trans_le (h.blocks.upper a₀)),h.axis (h.blocks.room a₀)] at u
  exact Fin.ext u

theorem stable (a₀ : t < D.1) (s : cut D t ≤ k) (u : k ≤ l) (e : l < cut D (t+1)) :
    tip k = tip l :=
  (h.constant a₀ s (u.trans_lt e)).trans (h.constant a₀ (s.trans u) e).symm

theorem inclusion (a₀ : t < D.1) (s : cut D t ≤ k) (u : k ≤ l) (e : l < cut D (t+1)) :
    zone k ⊆ zone l := by
  have b := e.trans_le (h.blocks.upper a₀)
  have v := (h.proper (u.trans_lt b)).pivot
  rw [h.stable a₀ s u e] at v
  exact h.nested u b v (h.proper b).pivot


end Raw

structure Partition  (D : Postorder.Split.Table)
    (pick : ℕ → Prop) (L : Layers) : Prop where
  source : ∀ k < L.1, block L k < D.1
  strict : ∀ k l, k < l → l < L.1 → block L k < block L l
  nonempty : ∀ k < L.1, start L k ≤ stop L k
  exact : ∀ k < L.1, ∀ l, start L k ≤ l ∧ l ≤ stop L k ↔
    cut D (block L k) ≤ l ∧ l < cut D (block L k+1) ∧ pick l
  locate : ∀ t < D.1, ∀ l, cut D t ≤ l → l < cut D (t+1) → pick l →
    ∃ k < L.1, block L k = t


namespace Partition
variable (z₀ : Partition D pick L)
include z₀

theorem first (w : k < L.1) :
    cut D (src k) ≤ lo₀ k ∧ lo₀ k < cut D (src k+1) ∧ pick (lo₀ k) :=
  (z₀.exact k w _).mp ⟨le_rfl,z₀.nonempty k w⟩

theorem last (w : k < L.1) :
    cut D (src k) ≤ hi₀ k ∧ hi₀ k < cut D (src k+1) ∧ pick (hi₀ k) :=
  (z₀.exact k w _).mp ⟨z₀.nonempty k w,le_rfl⟩

theorem le : L.1 ≤ D.1 := by
  rcases Nat.eq_zero_or_pos L.1 with a|a
  · omega
  have p (k : ℕ) (h : k < L.1) : k ≤ src k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ i ih => exact (ih (by omega)).trans_lt (z₀.strict i _ (by omega) h)
  have a₀ := p (L.1-1) (by omega)
  have b₀ := z₀.source (L.1-1) (by omega)
  omega

variable (h : Raw n χ κ D p₀)
include h

theorem bound (u : k < L.1) : hi₀ k < κ.1 :=
  (z₀.last u).2.1.trans_le (h.blocks.upper (z₀.source _ u))

theorem ordered (z : k < l) (u : l < L.1) : hi₀ k < lo₀ l :=
  ((z₀.last (z.trans u)).2.1.trans_le
    (h.blocks.mono (z₀.strict _ _ z u) (z₀.source _ u).le)).trans_le (z₀.first u).1

theorem covers (r : t < κ.1) (a : pick t) :
    ∃ k < L.1, lo₀ k ≤ t ∧ t ≤ hi₀ k := by
  obtain ⟨v,u,p,g⟩ := h.blocks.inside r
  obtain ⟨k,b,f⟩ := z₀.locate v u t p g a
  exact ⟨k,b,(z₀.exact _ b _).mpr (by rw [f];exact ⟨p,g,a⟩)⟩

theorem intervals (u : k < L.1) (v : lo₀ k ≤ t) (w : t ≤ r) (s : r ≤ hi₀ k) :
    tip t = tip r ∧ zone t ⊆ zone r := by
  have x₀ := (z₀.first u).1.trans v
  have y₀ := s.trans_lt (z₀.last u).2.1
  exact ⟨h.stable (z₀.source _ u) x₀ w y₀,h.inclusion (z₀.source _ u) x₀ w y₀⟩

local notation "φ" => compact n κ L p₀
local notation "Λ" => orderTag n (compact n κ L p₀)
local notation "place" => Old.area n (compact n κ L p₀)
local notation "ax" => Old.pin n (compact n κ L p₀)
local notation "u₁" => Old.delta n κ
local notation "u₂" => Old.delta n (compact n κ L p₀)
local notation "slot" => lengthAt (orderTag n (compact n κ L p₀))
local notation "begin₀" => beginAt (orderTag n (compact n κ L p₀))


local notation "loc" => address n L p₀
theorem peak (w : k < L.1) : (Λ).col k (ax k) = 1 := by
  rw [Hull.entry w,Hull.read,h.axis (z₀.bound h w),pivot w]
  simp

theorem source_eq (w : k < L.1) (i : Fin n) (r : i ≠ tip (hi₀ k)) :
    u₂ k i = if lo₀ k ≤ loc k i.val ∧ loc k i.val ≤ hi₀ k
      then κ.2.2 (loc k i.val) i.val else 0 := by
  have p : i.val ≠ (tip (hi₀ k)).val := fun v => r (Fin.ext v)
  rw [Old.delta,offset,Hull.entry w,Hull.read,h.axis (z₀.bound h w),pivot w]
  simp [p,axis,Ne.symm r]

theorem present (w : k < L.1) (e : u₂ k i ≠ 0) :
    lo₀ k ≤ loc k i.val ∧ loc k i.val ≤ hi₀ k ∧ u₁ (loc k i.val) i = u₂ k i := by
  have r : i ≠ tip (hi₀ k) := by
    intro p
    rw [← pivot (p₀:=p₀) w] at p
    exact e (by rw [p];exact Old.column_off (z₀.peak h w))
  have f := z₀.source_eq h w i r
  rw [f] at e
  split at e
  next y =>
    have c := (z₀.intervals h w y.1 y.2 le_rfl).1
    have l := y.2.trans_lt (z₀.bound h w)
    have j : (Γ).col (loc k i.val) i = κ.2.2 (loc k i.val) i.val := rectangle_in _ l i.isLt
    refine ⟨y.1,y.2,?_⟩
    rw [f,ite_eq_left y,Old.delta,offset,c,j]
    simp [axis,Ne.symm r]
  exact (e rfl).elim

theorem proper (w : k < L.1) : ProperAt n χ (φ) k := by
  have e := h.proper (z₀.bound h w)
  refine ⟨?_,?_,Old.column_off (z₀.peak h w),?_,?_⟩
  · rw [header w,pivot w]
    exact e.addr
  · rw [mask w,pivot w]
    exact e.pivot
  · intro i f
    obtain ⟨u,v,p⟩ := z₀.present h w f
    rw [mask w]
    exact (z₀.intervals h w u v le_rfl).2
      ((h.proper (v.trans_lt (z₀.bound h w))).inside _ (p.trans_ne f))
  intro i f
  obtain ⟨u,v,p⟩ := z₀.present h w f
  rw [pivot w,← (z₀.intervals h w u v le_rfl).1]
  exact (h.proper (v.trans_lt (z₀.bound h w))).color _ (p.trans_ne f)

theorem valid : Orderly n (φ) := by
  constructor
  · intro k w
    have b := z₀.proper h (show k < L.1 from w)
    exact NR15.Log.block_change _ b.pivot b.inside
  · intro k l v w
    change l < L.1 at w
    rw [mask w,mask (v.trans w)]
    exact h.ordered.monotone _ _ ((z₀.ordered h v w).trans_le (z₀.nonempty l w)) (z₀.bound h w)
  intro k w
  exact change_unit (z₀.proper h w).diag


theorem straight : Match.Straight n χ (φ) :=
  ⟨z₀.valid h,fun _ a => (z₀.proper h a).addr,fun _ a => (z₀.proper h a).pivot,
    fun _ a => (z₀.proper h a).diag,fun _ a => (z₀.proper h a).inside,
    fun _ a => (z₀.proper h a).color⟩

theorem found (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k) : indexOf L t = k := by
  have u : ∃ j < L.1, lo₀ j ≤ t ∧ t ≤ hi₀ j := ⟨k,w,a,b⟩
  rw [indexOf,dite_eq_left u]
  obtain ⟨d,v,r⟩ := u.choose_spec
  rcases lt_trichotomy u.choose k with y|y|y
  · exact ((z₀.ordered h y w).not_ge (a.trans r)).elim
  · exact y
  exact ((z₀.ordered h y d).not_ge (v.trans b)).elim

theorem interval (w : k < L.1) (u : t < κ.1) :
    pick t ∧ indexOf L t = k ↔ lo₀ k ≤ t ∧ t ≤ hi₀ k := by
  constructor
  · rintro ⟨g,r⟩
    obtain ⟨v,b,x,y⟩ := z₀.covers h u g
    have e := (z₀.found h b x y).symm.trans r
    exact e ▸ And.intro x y
  rintro ⟨e,p⟩
  exact ⟨((z₀.exact _ w _).mp ⟨e,p⟩).2.2,z₀.found h w e p⟩

theorem pin (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k) :
    tip t = tip (hi₀ k) := (z₀.intervals h w a b le_rfl).1

theorem datum (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k)
    (u : i ≠ tip (hi₀ k)) : u₁ t i = κ.2.2 t i.val := by
  have e : (Γ).col t i = κ.2.2 t i.val := rectangle_in _ (b.trans_lt (z₀.bound (κ:=κ) h w)) i.isLt
  rw [Old.delta,offset,z₀.pin h w a b,e]
  simp [axis,Ne.symm u]

theorem located (w : k < L.1) (a : lo₀ k ≤ t) (b : t ≤ hi₀ k)
    (u : u₁ t i ≠ 0) : loc k i.val = t := by
  have r := z₀.pin h w a b
  have e := b.trans_lt (z₀.bound h w)
  have s : i ≠ tip t := fun m => u (by rw [m];exact (h.proper e).diag)
  obtain ⟨x,y,_⟩ := (z₀.exact k w _).mp ⟨a,b⟩
  have v : i.val ≠ point κ t := by rw [h.axis e]; exact fun e => s (Fin.ext e)
  have d := h.sound.tracks (src k) (z₀.source _ w) t x y i.val
    (i.isLt.trans_eq h.sound.width.symm) v
    ((z₀.datum h w a b (by rwa [← r])).symm.trans_ne u)
  change p₀ (src k * κ.2.1.1 + i.val) = t at d
  exact (show κ.2.1.1 = n from h.sound.width) ▸ d

theorem vector (w : k < L.1) :
    (∑ t ∈ range κ.1, if pick t ∧ indexOf L t = k then u₁ t else 0) = u₂ k := by
  funext i
  rw [Finset.sum_apply]
  have vanishing (t) (g : t ∈ range κ.1) (r : t ≠ loc k i.val) :
      (if pick t ∧ indexOf L t = k then u₁ t else 0) i = 0 := by
    by_cases f : pick t ∧ indexOf L t = k
    · rw [ite_eq_left f]
      obtain ⟨a,b⟩ := (z₀.interval h w (mem_range.mp g)).mp f
      exact Classical.byContradiction (fun u => r (z₀.located h w a b u).symm)
    rw [ite_eq_right f]
    rfl
  by_cases r : lo₀ k ≤ loc k i.val ∧ loc k i.val ≤ hi₀ k
  · have b := r.2.trans_lt (z₀.bound h w)
    rw [sum_eq_single_of_mem _ (mem_range.mpr b) vanishing,
      ite_eq_left ((z₀.interval h w b).mpr r)]
    by_cases j : i = tip (hi₀ k)
    · subst i
      have v := (h.proper b).diag
      rw [z₀.pin h w r.1 r.2] at v
      have q := (z₀.proper h w).diag
      rw [pivot w] at q
      exact v.trans q.symm
    rw [z₀.source_eq h w _ j,ite_eq_left r]
    exact z₀.datum h w r.1 r.2 j
  have y : u₂ k i = 0 := by
    by_contra b
    obtain ⟨a,c,_⟩ := z₀.present h w b
    exact r ⟨a,c⟩
  rw [y]
  apply sum_eq_zero
  intro t g
  by_cases a : t = loc k i.val
  · subst t
    rw [ite_eq_right (fun e => r ((z₀.interval h w (mem_range.mp g)).mp e))]
    rfl
  exact vanishing t g a

theorem batch (w : k < L.1) :
    chain (Reel.step n κ) (fun t => pick t ∧ indexOf L t = k) κ.1 =
    Reel.step n (φ) k := by
  have p (t : ℕ) (e : t < κ.1) (a : pick t ∧ indexOf L t = k) :
      tip t = tip (hi₀ k) :=
    let g := (z₀.interval h w e).mp a
    z₀.pin h w g.1 g.2
  have y (t : ℕ) (e : t < κ.1) (a : pick t ∧ indexOf L t = k) :
      u₁ t (tip (hi₀ k)) = 0 := by
    rw [← p t e a]
    exact (h.proper e).diag
  rw [constant_prod (fun t => pick t ∧ indexOf L t = k) _ p y,z₀.vector h w,Reel.step,pivot w]

theorem compressed :
    chain (Reel.step n κ) (pick) κ.1 = Spur.series (Reel.step n (φ)) L.1 := by
  have b (t : ℕ) (e : t < κ.1) (a : pick t) :
      indexOf L t < L.1 ∧ lo₀ (indexOf L t) ≤ t ∧ t ≤ hi₀ (indexOf L t) := by
    obtain ⟨k,w,u,v⟩ := z₀.covers h e a
    rw [z₀.found h w u v]
    exact ⟨w,u,v⟩
  have comm (i j : ℕ) (a : i < j) (u : j < κ.1) (f : pick i) (g : pick j)
      (v : indexOf L j < indexOf L i) : Commute (Reel.step n κ i) (Reel.step n κ j) := by
    have t := b i (a.trans u) f
    exact False.elim ((z₀.ordered h v t.1).not_ge ((t.2.1.trans a.le).trans (b j u g).2.2))
  rw [packets comm (n:=L.1) (fun i e f => (b i e f).1),Spur.series]

  exact match_series (b:=L.1) (g:=Reel.step n (φ)) (fun i u => z₀.batch h u)

theorem stack_card (i : Fin n) (g : ∀ i : Fin n,
    #((range κ.1).filter fun k => pick k ∧ i ∈ Old.area n κ k) ≤ a) :
    (Perch.stack (φ) i).card ≤ a := by
  refine le_trans (card_le_card_of_injOn (hi₀) ?_ ?_) (g i)
  · intro k u
    obtain ⟨x,y⟩ := Perch.in_stack.mp u
    change k < L.1 at x
    rw [Hull.mask x] at y
    exact mem_filter.mpr ⟨mem_range.mpr (z₀.bound h x),(z₀.last x).2.2,y⟩
  intro k u l v z
  have u' : k < L.1 := (Perch.in_stack.mp u).1
  have v' : l < L.1 := (Perch.in_stack.mp v).1
  rcases lt_trichotomy k l with r|r|r
  · exact ((z₀.ordered h r v').not_ge ((z₀.nonempty _ v').trans_eq z.symm)).elim
  · exact r
  exact ((z₀.ordered h r u').not_ge ((z₀.nonempty _ u').trans_eq z)).elim

end Partition

end NR15.Root.Slice
