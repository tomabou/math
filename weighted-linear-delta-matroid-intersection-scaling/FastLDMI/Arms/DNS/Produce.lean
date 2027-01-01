import FastLDMI.Arms.DNS.Budgets
import FastLDMI.Arms.DNS.Deterministic
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # Totality and correctness of the charged splitter -/

open Coordinates
variable {l r : List V} {mate : V → V} {xs : List V} {T : Seg V}
    {v : V} {f g : V → K}
variable [Fintype V] [DecidableEq K]
    {P Q L R : List (Site V K)} {m' : ℕ} {c : Measured (Fork V K)}


def PathGoal (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) (s : Finset V) :=
  ∀ (xs : List V) (mate : V → V) (v : V) (T : Seg V),
    s.Nonempty → Partners h s mate → Index B xs k s T →
    ∃ P n, Chain d h B k xs mate v s T P n ∧ Slice h B s P ∧
      n ≤ path k xs.length s.card + reserve xs k T

def FreshGoal (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) (s : Finset V) :=
  ∃ P n, Fresh d h B k s P n ∧ Slice h B s P ∧ n ≤ total k s.card

theorem restart (w : Clean h B s) (e : s.card ≤ 2^k) (p : PathGoal d h B k s) :
    FreshGoal d h B k s := by
  by_cases b : s.Nonempty
  · have z := length_order d s
    have q := order_set d s
    have r := order_nodup d s
    have t := card_pos.mpr b
    cases a : order d s with
    | nil => rw [a,List.length_nil] at z;omega
    | cons v l =>
      rw [a] at z q r
      have g := partners_ok w.binary w.whole q
      obtain ⟨u,f⟩ := start B v (v :: l) (by simp) (z.le.trans e) r
      rw [q] at u
      obtain ⟨P,m,y,c,i⟩ := p _ _ v _ b g u
      refine ⟨_,_,.init a y,c,?_⟩
      rw [← z] at i ⊢
      exact charge_start (by simp) (partners_time _ _) f i
  have y := not_nonempty_iff_eq_empty.mp b
  subst s
  exact ⟨_,_,.empty,.nil w,by simp [emptyFee,total,steps]⟩

def OnChildren (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) (s : Finset V) :=
  ∀ t ⊂ s, Clean h B t → t.card ≤ 2^k → PathGoal d h B k t ∧ FreshGoal d h B k t

theorem split_step (e : 2 < s.card) (i : Index B xs k s T) (m : Partners h s mate)
    (g : Cut d h B s xs k T c) (z : c = cut B mate xs k v (order d s) T)
    (ih : OnChildren d h B k s) :
    ∃ P n, Chain d h B k xs mate v s T P n ∧ Slice h B s P ∧
      n ≤ path k xs.length s.card + reserve xs k T := by
  let l := c.result.left.toFinset
  let r := c.result.right.toFinset
  obtain ⟨y,w,u⟩ := g.normalized
  have h' : l.card + r.card = s.card := by
    rw [← card_union_of_disjoint w.disjoint,g.decomp]
  have p : 0 < l.card := card_pos.mpr g.active
  have a : l.card ≤ r.card := g.size
  have lv : l ⊆ s := subset_union_left.trans g.decomp.subset
  have rv : r ⊆ s := subset_union_right.trans g.decomp.subset
  have sc : r ⊂ s := ⟨rv,fun t => (show r.card < s.card by omega).not_ge (card_le_card t)⟩
  have d' := card_le_card i.subset
  rw [i.size] at d'
  have lM : l.card ≤ xs.length := (card_le_card lv).trans d'
  obtain ⟨P,b,j,t⟩ := poured d c.result.column g.first
  obtain ⟨o,q⟩ := t.correct g.first
  have k' := o.flow.march
  have y' : b.card ≤ l.card := card_le_card k'.sub
  have bs : b ⊂ s := ⟨k'.sub.trans lv,fun t =>
    (show b.card < s.card by omega).not_ge (card_le_card t)⟩
  have clean := g.first.restrict k'.sub (k'.whole g.first.whole)
  obtain ⟨L,h₀,f,p',m'⟩ := (ih b bs clean ((card_le_card bs.1).trans i.card)).2
  obtain ⟨R,h₁,r₀,r₁,r₂⟩ := (ih r sc g.second g.index.card).1 _ _ v _
    (card_pos.mp (p.trans_le a)) (m.restrict rv) g.index
  refine ⟨_,_,.split e z t f r₀,?_,?_⟩
  · rw [finishList_result]
    exact g.decomp ▸ visible_join g.active g.size w u o p' r₁
  have lp : L.length ≤ l.card :=
    (Nat.le_add_right _ _).trans ((march_size p'.march).trans y')
  have pp : P.length ≤ l.card := (Nat.le_add_right _ _).trans (march_size k')
  rw [finishList_time,← h']
  exact charge_chain p lM a y' lp pp g.time q m' r₂

theorem complete (d : Axis V) (w : Clean h B s) (e : s.card ≤ 2^k) :
    PathGoal d h B k s ∧ FreshGoal d h B k s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have t : PathGoal d h B k s := by
      intro xs mate v T a p g
      by_cases y : s.card ≤ 2
      · have r := card_pos.mpr a
        exact ⟨_,_,.leaf y,.one (X := singletonSite K s _) w
          (w.single (order_head d v r) y) y,
          (tiny_bound _ _ _ r y).trans (Nat.le_add_right _ _)⟩
      have z := lt_of_not_ge y
      exact split_step z g p (cut_ok d v p w z g) rfl ih
    exact ⟨t,restart w e t⟩

end FastLDMI.Arms.DNS
