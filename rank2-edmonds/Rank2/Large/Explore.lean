import Rank2.Large.Order
import Rank2.Large.Probe

/-! Depth-first blocking search. At an unsuccessful vertex the next
probe of its parent ignores that vertex. Each failure can therefore be
charged at most twice across the phase. A successful probe is charged
to the new slot it fixes. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint

open Run Flow Finset
variable {E I K : Type} [Field K] [DecidableEq K]
  [DecidableEq E] [Fintype E] [Online.Address E] [DecidableEq I] [Fintype I] [Online.Address I]
  {n d : ℕ} {W : Wire} {u : W K} {h : K → ℕ} {w H : ℕ}
  {o : Owner n I E} {X : Matrix (Slot n I) E K} {A : Matrix I E K}
  {S D D' : Finset E} {l : E → ℕ} {p : Slot n I → ℕ}
  {r : Probe W n I E} {x : E}

/-- Read or store one address whose value is fixed by previous branches. -/
def record {α : Type} [Fintype α] {β : Type} (a : α) (v : β) : Flow W W β :=
  note (.addr a) v

theorem record_spec {α : Type} [Fintype α] {β : Type}
    (h : K → ℕ) (u : W K) (a : α) (v : β) : Holds (record a v) h u u v 1 0 :=
  note_spec (r := Code.addr a) (y := a) ⟨rfl,le_rfl,le_rfl⟩ v

abbrev Answer (n : ℕ) (I E : Type) := Finset E × Option (Route n I E)

def dfs (l : E → ℕ) (p : Slot n I → ℕ) (o : Owner n I E) (r : Probe W n I E) :
    ℕ → E → Finset E → Flow W W (Answer n I E)
  | 0, _, D => ret (D,none)
  | fuel+1, x, D =>
    (edges l p D o r x).bind fun
      | none => record x (insert x D, none)
      | some j =>
        (record (o j) (o j)).bind fun
          | none => record (x,j) (D,some [(x,j)])
          | some y =>
            (dfs l p o r fuel y D).bind fun
              | (D',none) => dfs l p o r fuel x D'
              | (D',some t) => record (x,j) (D',some ((x,j)::t))

structure Explored (A : Matrix I E K) (S : Finset E) (l : E → ℕ) (d : ℕ)
    (p : Slot n I → ℕ) (D : Finset E) (o : Owner n I E)
    (X : Matrix (Slot n I) E K) (x : E) (D' : Finset E)
    (t : Option (Route n I E)) : Prop where
  final : Phase A S l d p D' o X
  more : D ⊆ D'
  higher : ∀ z ∈ D', z ∉ D → l x ≤ l z
  answer : match t with
    | none => x ∈ D'
    | some u => Trail l p D' o X x u

def visits (D D' : Finset E) (t : Option (Route n I E)) :=
  match t with
  | none => 2*(D'.card-D.card)-1
  | some u => 2*(D'.card-D.card)+u.length

def visitCost (a w : ℕ) := probeCost a w + 2

omit [Fintype E] [DecidableEq E] [DecidableEq K] [Online.Address E] [Online.Address I] in
theorem Explored.grew (he : Explored A S l d p D o X x D' none) (hx : x ∉ D) :
    D.card < D'.card :=
  card_lt_card ⟨he.more,fun hr => hx (hr he.answer)⟩

set_option maxHeartbeats 800000 in
theorem dfs_spec (hr : Probes r h u X w H) (hl : ∀ z, l z ≤ d) (fuel : ℕ)
    (hp : Phase A S l d p D o X) (hx : x ∉ D)
    (hf : Fintype.card E + d < fuel + D.card + l x) :
    ∃ D' t, Explored A S l d p D o X x D' t ∧
      Holds (dfs l p o r fuel x D) h u u (D',t)
        (visits D D' t * visitCost (footprint n I E) w) H := by
  induction fuel generalizing x D with
  | zero => have := card_le_univ D; have := hl x; omega
  | succ fuel ih =>
    obtain ⟨j,hj,hw⟩ := edge_scan hr l p D o x
    rw [dfs]
    cases j with
    | none =>
      refine ⟨insert x D,none,⟨hp.close hj,subset_insert ..,?_,mem_insert_self ..⟩,?_⟩
      · intro z hz hn
        exact (Or.resolve_right (mem_insert.mp hz) hn).symm ▸ le_rfl
      · refine Holds.weaken (Holds.bind hw (record_spec h u x _)) ?_ ?_
        · simp [visits,card_insert_of_notMem hx,visitCost]
        · omega
    | some j =>
      change Edge l p D o X x j at hj
      cases he : o j with
      | none =>
        refine ⟨D,some [(x,j)],⟨hp,fun _ h => h,fun _ h n => (n h).elim,
          Trail.last hj he⟩,?_⟩
        have htag : Holds (record (o j) (o j)) h u u none 1 0 := by
          rw [he]; exact record_spec _ _ _ _
        refine Holds.weaken (Holds.bind hw (Holds.bind htag (record_spec h u (x,j) _))) ?_ ?_
        · simp [visits,visitCost]
        · omega
      | some y =>
        have htag : Holds (record (o j) (o j)) h u u (some y) 1 0 := by
          rw [he]; exact record_spec _ _ _ _
        obtain ⟨heq,hy⟩ := hj.dest.real he
        have hlev := hj.tight
        obtain ⟨D₁,t₁,ha,ta⟩ := ih hp hy (by omega)
        have hD := card_le_card ha.more
        cases t₁ with
        | some t =>
          have ht : Trail l p D₁ o X y t := ha.answer
          have he' : Edge l p D₁ o X x j :=
            ⟨hj.tight,hj.nz,by simpa [Open,he,heq] using ht.alive ha.final⟩
          refine ⟨D₁,some ((x,j)::t),⟨ha.final,ha.more,?_,Trail.step he' he ht⟩,?_⟩
          · intro z hz hn
            exact le_trans (by omega : l x ≤ l y) (ha.higher z hz hn)
          · refine Holds.weaken (Holds.bind hw (Holds.bind htag (Holds.bind ta
              (record_spec h u (x,j) _)))) ?_ ?_
            · simp only [visits,List.length_cons,← Nat.add_assoc,Nat.add_mul,one_mul,visitCost]
              omega
            · omega
        | none =>
          have hd := ha.grew hy
          have hx' : x ∉ D₁ := fun hz => by have := ha.higher x hz hx; omega
          obtain ⟨D₂,t₂,hb,tb⟩ := ih ha.final hx' (by omega)
          have hD' := card_le_card hb.more
          refine ⟨D₂,t₂,⟨hb.final,ha.more.trans hb.more,?_,hb.answer⟩,?_⟩
          · intro z hz hn
            by_cases hz' : z ∈ D₁
            · exact le_trans (by omega : l x ≤ l y) (ha.higher z hz' hn)
            · exact hb.higher z hz hz'
          · refine Holds.weaken (Holds.bind hw (Holds.bind htag (Holds.bind ta tb))) ?_ ?_
            · have hc : visits D D₂ t₂ =
                  visits (n := n) (I := I) D D₁ none + visits D₁ D₂ t₂ + 1 := by
                cases t₂ with
                | none => have := hb.grew hx'; simp only [visits]; omega
                | some t => simp only [visits]; omega
              rw [hc,Nat.add_mul,Nat.add_mul,one_mul]
              unfold visitCost
              omega
            · omega

end Rank2.Large.Paint
