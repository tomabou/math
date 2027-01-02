import NR15.Root.MdTaper
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Perch
open NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


def up (κ : Replace.Packet F) (k t : ℕ) :=
  decide (k < t) && places κ t (point κ k)

def rank (κ : Replace.Packet F) (k : ℕ) := (enumerate (up κ k) κ.1).1

def strict (κ : Replace.Packet F) (i : Fin n) (k : ℕ) :=
  (range κ.1).filter fun t => k < t ∧ i ∈ Old.area n κ t

def stack (κ : Replace.Packet F) (i : Fin n) :=
  (range κ.1).filter fun t => i ∈ Old.area n κ t

structure Sound (n d : ℕ) [NeZero n] (κ : Replace.Packet F) : Prop where
  ordered : Orderly n κ
  proper : ∀ {k}, k < κ.1 → Proper n d κ k

structure Tree (n d N H M : ℕ) [NeZero n] (κ : Replace.Packet F) : Prop extends
    Sound n d κ, Widths n d N H κ where
  active : 0 < M
  short : M ≤ H
  depth : ∀ i : Fin n, (stack κ i).card ≤ M*M

theorem in_strict : l ∈ strict κ i k ↔ l < κ.1 ∧ k < l ∧ i ∈ zone l := by
  simp [strict]

theorem in_stack : l ∈ stack κ i ↔ l < κ.1 ∧ i ∈ zone l := by
  simp [stack]

namespace Sound
variable (h : Sound n d κ)
include h

theorem same (u : k < l) (v : l < κ.1) (a : i ∈ zone k) (b : j ∈ zone k) :
    i ∈ zone l ↔ j ∈ zone l := by
  rcases h.ordered.monotone k l u v with w|w
  · exact iff_of_true (w a) (w b)
  exact iff_of_false (fun x => Set.disjoint_left.mp w x a)
    (fun x => Set.disjoint_left.mp w x b)

theorem rank_eq (u : k < κ.1) (b : i ∈ zone k) : rank κ k = (strict κ i k).card := by
  have r : rank κ k = #((range κ.1).filter fun j => up κ k j) :=
    (Compact.built (up κ k) κ.1).size
  rw [r]
  congr 1
  ext t
  rw [mem_filter,mem_range,up,Bool.and_eq_true,decide_eq_true_eq,in_strict]
  apply and_congr_right
  intro y
  apply and_congr_right
  intro z
  rw [Spur.point,(h.proper u).addr]
  exact h.same z y (h.proper u).pivot b

theorem before (u : k < l) (v : l < κ.1) (a : i ∈ zone k) (b : i ∈ zone l) :
    rank κ l < rank κ k := by
  rw [h.rank_eq v b,h.rank_eq (u.trans v) a]
  refine card_lt_card ⟨?_,?_⟩
  · intro t y
    obtain ⟨f,g,r⟩ := in_strict.mp y
    exact in_strict.mpr ⟨f,u.trans g,r⟩
  exact fun s => (Nat.lt_irrefl l) (in_strict.mp (s (in_strict.mpr ⟨v,u,b⟩))).2.1

theorem next (e : Edge (Γ) k l) : rank κ k = rank κ l + 1 := by
  obtain ⟨i,a,r,v,b,f⟩ := e
  change l < κ.1 at v
  have u : k < l := r
  have y : strict κ i k = insert l (strict κ i l) := by
    ext t
    rw [in_strict,mem_insert,in_strict]
    constructor
    · rintro ⟨m,j,z⟩
      rcases lt_trichotomy t l with q|q|q
      · exact (f t j q z).elim
      · exact .inl q
      exact .inr ⟨m,q,z⟩
    rintro (rfl|⟨m,j,z⟩)
    · exact ⟨v,u,b⟩
    exact ⟨m,u.trans j,z⟩
  rw [h.rank_eq v b,h.rank_eq (u.trans v) a,y,card_insert_of_notMem]
  simp [strict]

end Sound

namespace Tree
variable (h : Tree n d N H M κ)
include h

theorem limit (u : k < κ.1) : rank κ k < M*M := by
  have y := (h.proper u).pivot
  rw [h.toSound.rank_eq u y]
  refine (card_lt_card ?_).trans_le (h.depth (tip k))
  refine ⟨fun l f => in_stack.mpr ⟨(in_strict.mp f).1,(in_strict.mp f).2.2⟩,?_⟩
  intro s
  exact (Nat.lt_irrefl k) (in_strict.mp (s (in_stack.mpr ⟨u,y⟩))).2.1

end Tree

def receipt (κ : Replace.Packet F) (k : ℕ) : Replace.Directive :=
  let x := κ.2.1.2 k
  (x.1,x.2.1,(rank κ k:ℤ),1,x.2.2.2.2)

/-- Only the auxiliary price and length fields are changed. -/
def fresh (κ : Replace.Packet F) : Replace.Packet F :=
  (κ.1,(κ.2.1.1,tab (0,fun _ => 0,0,0,fun _ => false) κ.1 (receipt κ)),κ.2.2)

theorem label (e : k < κ.1) : (fresh κ).2.1.2 k = receipt κ k :=
  tab_in (0,fun _ => 0,0,0,fun _ => false) (receipt κ) e

theorem area_eq (e : k < κ.1) : Old.area n (fresh κ) k = zone k := by
  ext i
  change ((fresh κ).2.1.2 k).2.2.2.2 i.val = true ↔ _
  rw [label e]
  rfl

theorem pin_eq (e : k < κ.1) : Old.pin n (fresh κ) k = tip k := by
  unfold Old.pin
  rw [label e]
  rfl

theorem delta_eq (e : k < κ.1) : Old.delta n (fresh κ) k = Old.delta n κ k := by
  rw [Old.delta,Old.delta,pin_eq e]
  rfl

theorem step_eq (e : k < κ.1) : Reel.step n (fresh κ) k = Reel.step n κ k := by
  rw [Reel.step,Reel.step,pin_eq e,delta_eq e]

theorem sign_eq (e : k < κ.1) :
    beginAt (orderTag n (fresh κ)) k = (rank κ k:ℤ) ∧
    lengthAt (orderTag n (fresh κ)) k = 1 := by
  change ((fresh κ).2.1.2 k).2.2.1 = _ ∧ ((fresh κ).2.1.2 k).2.2.2.1 = _
  rw [label e]
  exact ⟨rfl,rfl⟩

theorem Sound.recode (h : Sound n d κ) : Sound n d (fresh κ) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro o e
    change o < κ.1 at e
    rw [step_eq e,area_eq e]
    exact h.ordered.localAt o e
  · intro i j a b
    change j < κ.1 at b
    rw [area_eq b,area_eq (a.trans b)]
    exact h.ordered.monotone _ _ a b
  · intro o e
    change o < κ.1 at e
    rw [step_eq e]
    exact h.ordered.unit o e
  intro k e
  change k < κ.1 at e
  have y := h.proper e
  constructor
  · rw [pin_eq e,label e];exact y.addr
  · rw [pin_eq e,area_eq e];exact y.pivot
  · rw [pin_eq e,delta_eq e];exact y.diag
  · rw [area_eq e,delta_eq e];exact y.inside
  rw [pin_eq e,delta_eq e];exact y.color

theorem edge_back (e : Edge (orderTag n (fresh κ)) k l) : Edge (Γ) k l := by
  obtain ⟨i,a,u,v,b,w⟩ := e
  change l < κ.1 at v
  have y : k < l := u
  refine ⟨i,?_,u,v,?_,?_⟩
  · change i ∈ zone k
    rw [← area_eq (y.trans v)]
    exact a
  · change i ∈ zone l
    rw [← area_eq v]
    exact b
  intro t c g
  change i ∉ zone t
  rw [← area_eq (g.trans v)]
  exact w _ c g

theorem Sound.opened (h : Sound n d κ) :
    Spur.Window n (fresh κ) (fun k _ => rank κ k) := by
  refine ⟨?_,?_⟩
  · intro k l e i a z
    obtain ⟨j,ga,lo,hi,gb,_⟩ := (show Edge (orderTag n (fresh κ)) k l from e)
    have v : l < κ.1 := hi
    have u : k < l := lo
    have w := (h.recode.ordered.monotone k l u v).resolve_right
      (fun y => Set.disjoint_left.mp y gb ga) a
    rw [(sign_eq (n:=n) (u.trans v)).2,h.next (edge_back e)]
    exact ⟨w,by simp⟩
  intro k e i a
  change k < κ.1 at e
  have p := h.recode.proper e
  rw [(sign_eq (n:=n) e).1,(sign_eq (n:=n) e).2]
  refine ⟨?_,le_rfl,by omega⟩
  by_cases b : i = Old.pin n (fresh κ) k
  · subst i;exact p.pivot
  apply p.inside
  rw [Old.delta,offset]
  simpa [Skew.axis,b,Ne.symm b] using a


end NR15.Root.Perch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Perch
open NR15.Spur NR15.Filtered
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l b t r a d o i₀ j₀ q c u v : ℕ} [NeZero n]
  {i j : Fin n} {x : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {N H M Q : ℕ} {m : Mem Bool} {Z : List (Fin n)}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

local notation "Γ" => orderTag n κ
local notation "zone" => Old.area n κ
local notation "tip" => Old.pin n κ


def skim (κ : Replace.Packet F) (b : Mem Bool) : Replace.Packet F :=
  let y := enumerate b κ.1
  (y.1,(κ.2.1.1,tab (0,fun _ => 0,0,0,fun _ => false) y.1 (fun j => κ.2.1.2 (y.2 j))),
    tab (fun _ => 0) y.1 (fun j => κ.2.2 (y.2 j)))

variable {f : Mem Bool}
local notation "ad" => enumerate f (Prod.fst κ)
local notation "γ" => skim κ f

theorem skim_le (κ : Replace.Packet F) (f : Mem Bool) : (skim κ f).1 ≤ κ.1 := by
  change (enumerate f κ.1).1 ≤ _
  have w : (enumerate f κ.1).1 = #((range κ.1).filter fun i => f i) := (Compact.built f κ.1).size
  rw [w]
  exact (card_filter_le ..).trans_eq (card_range _)

theorem kept (v : k < (ad).1) : (ad).2 k < κ.1 ∧ f ((ad).2 k) :=
  (enumerate_spec f κ.1).valid _ v

theorem cropped (v : k < (ad).1) :
    (γ).2.1.2 k = κ.2.1.2 ((ad).2 k) :=
  tab_in (0,fun _ => 0,0,0,fun _ => false) (fun j => κ.2.1.2 ((ad).2 j)) v

theorem short_zone (v : k < (ad).1) : Old.area n (γ) k = zone ((ad).2 k) := by
  ext i
  change ((γ).2.1.2 k).2.2.2.2 i.val = true ↔ _
  rw [cropped v]
  rfl

theorem short_pin (v : k < (ad).1) : Old.pin n (γ) k = tip ((ad).2 k) := by
  unfold Old.pin
  rw [cropped v]

theorem short_delta (v : k < (ad).1) :
    Old.delta n (γ) k = Old.delta n κ ((ad).2 k) := by
  rw [Old.delta,Old.delta,short_pin v]
  have z : (orderTag n (γ)).col k = (Γ).col ((ad).2 k) := by
    funext i
    change rectangle (ad).1 n (tab (fun _ => 0) (ad).1
      (fun j => κ.2.2 ((ad).2 j))) k i.val = rectangle κ.1 n κ.2.2 ((ad).2 k) i.val
    rw [rectangle_in _ v i.isLt,rectangle_in _ (kept v).1 i.isLt,tab_in _ _ v]
  rw [z]

theorem short_step (v : k < (ad).1) :
    Reel.step n (γ) k = Reel.step n κ ((ad).2 k) := by
  rw [Reel.step,Reel.step,short_pin v,short_delta v]

theorem Sound.trim (h : Sound n d κ) (f : Mem Bool) : Sound n d (skim κ f) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro k v
    rw [short_zone v,short_step v]
    exact h.ordered.localAt _ (kept v).1
  · intro i j a b
    rw [short_zone b,short_zone (a.trans b)]
    exact h.ordered.monotone _ _ (Postorder.Split.Pages.enum_lt f _ a b) (kept b).1
  · intro k v
    rw [short_step v]
    exact h.ordered.unit _ (kept v).1
  intro k v
  have z := h.proper (kept v).1
  constructor
  · rw [cropped v,short_pin v]
    exact z.addr
  · rw [short_zone v,short_pin v]
    exact z.pivot
  · rw [short_delta v,short_pin v]
    exact z.diag
  · rw [short_delta v,short_zone v]
    exact z.inside
  rw [short_delta v,short_pin v]
  exact z.color

theorem word :
    chain (Reel.step n κ) (fun j => f j) κ.1 =
      series (Reel.step n (γ)) (γ).1 := by
  refine Filtered.reorder (R:=fun k l => l < (ad).1 ∧ (ad).2 l = k) ?_ ?_ ?_ ?_ ?_ ?_
  · intro k v t
    obtain ⟨j,w,u⟩ := (enumerate_spec f κ.1).all k v t
    exact ⟨j,w,trivial,w,u⟩
  · intro j v _
    exact ⟨_,(kept v).1,(kept v).2,v,rfl⟩
  · rintro k l ⟨v,rfl⟩
    exact (short_step v).symm
  · exact fun k l j a b => (enumerate_spec f κ.1).inject _ a.1 _ b.1 (a.2.trans b.2.symm)
  · exact fun k l j a b => a.2.symm.trans b.2
  rintro k l h j ⟨a,rfl⟩ ⟨b,rfl⟩ r s
  exact (r.not_ge (Postorder.Split.Pages.enum_lt f _ s b).le).elim

def index (M : ℕ) (κ : Replace.Packet F) (k : ℕ) := M - (rank κ k / M + 1)
def row (M : ℕ) (κ : Replace.Packet F) (q k : ℕ) :=
  decide ((M-(q+1))*M ≤ rank κ k) && decide (rank κ k < (M-q)*M)
def packet (M : ℕ) (κ : Replace.Packet F) (q : ℕ) := fresh (skim κ (row M κ q))

namespace Tree
variable (v₀ : Tree n d N H M κ)
include v₀

theorem pos (v : k < κ.1) : index M κ k < M := by
  unfold index
  exact Nat.sub_lt v₀.active (Nat.succ_pos _)

theorem index_iff (v : k < κ.1) (u : q < M) : row M κ q k ↔ index M κ k = q := by
  have z := (Nat.div_lt_iff_lt_mul v₀.active).mpr (v₀.limit v)
  rw [row,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,
    ← Nat.div_lt_iff_lt_mul v₀.active,← Nat.le_div_iff_mul_le v₀.active,index]
  omega

theorem bound (q : ℕ) (i : Fin n) :
    (stack (skim κ (row M κ q)) i).card ≤ M := by
  let F₀ := row M κ q
  let e := enumerate F₀ κ.1
  have a (k : ℕ) (w : k ∈ stack (skim κ F₀) i) :
      e.2 k < κ.1 ∧ i ∈ zone (e.2 k) ∧ rank κ (e.2 k) ∈ Ico ((M-(q+1))*M) ((M-q)*M) := by
    obtain ⟨p,b⟩ := in_stack.mp w
    rw [short_zone p] at b
    obtain ⟨u,c⟩ := kept p
    simp only [F₀,row,Bool.and_eq_true,decide_eq_true_eq] at c
    exact ⟨u,b,mem_Ico.mpr c⟩
  have x := card_le_card_of_injOn (s:=stack (skim κ F₀) i)
    (fun k => rank κ (e.2 k)) (fun k w => (a k w).2.2)
  have l : # (Ico ((M-(q+1))*M) ((M-q)*M)) ≤ M := by
    rw [Nat.card_Ico,← Nat.sub_mul]
    exact (Nat.mul_le_mul_right M (show M-q-(M-(q+1)) ≤ 1 by omega)).trans_eq (one_mul _)
  refine le_trans (x ?_) l
  intro k wk j wj y
  have b := a k wk
  have c := a j wj
  have p : e.2 k = e.2 j := by
    rcases lt_trichotomy (e.2 k) (e.2 j) with g|g|g
    · exact (y.symm.not_lt (v₀.toSound.before g c.1 b.2.1 c.2.1)).elim
    · exact g
    exact (y.not_lt (v₀.toSound.before g b.1 c.2.1 b.2.1)).elim
  exact (enumerate_spec F₀ κ.1).inject _ (in_stack.mp wk).1 _ (in_stack.mp wj).1 p

end Tree

end NR15.Root.Perch
