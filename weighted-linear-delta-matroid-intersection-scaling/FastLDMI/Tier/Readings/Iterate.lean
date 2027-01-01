import FastLDMI.Tier.Readings.Apply

/-! # The scan pays once per support visit and once per lost key -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Readings
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance Chronology Pulse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}
  {χ : V → List V} {ds : List V} {T₀ : Agenda V}

variable {b₂ b₃ : Desk V K}

def cost (n s : ℕ) (es : List (Traverse.Entry V K)) :=
  3+es.length*(121+n*124)+area es*((s+1)*56)

theorem event_bound (v : Axis V)
    (path : Expose.Path s P y M es (descend x h l z) (splice x.m h L N))
    (d : Current s P y M es (descend x h l z) (splice x.m h L N) A X b₂)
    (o : Opens s a b P x L h l z N) :
    let e := write x h l z
    (event v b₂ e).time + count x.m * duty v.len ≤
      114+v.len*124+e.item.scope.card*((s+1)*56)+count (descend x h l z).m * duty v.len := by
  obtain ⟨_,_,w⟩ := path.valid
  obtain ⟨i,ds,r⟩ := spare d o
  have t := (gather d o w v).1.rank_eq
  dsimp only
  rw [event_time _ _ r]
  let e := write x h l z
  have b := gather_time v e.item.scope e.origin b₂.cuts
  have f := refresh_time v e b₂.book b₂.columns (gathered v b₂ e) i ds
    (s:=s) (fun j => (d.sparse.size _).trans (Nat.add_le_add_right (bounded_visits path j) _))
  dsimp only at b
  rw [t,d.rank_eq] at b
  unfold refreshFee at f
  unfold e at f b
  linarith

theorem snoc_val (v : Axis V) (b : Desk V K) (es : List (Traverse.Entry V K))
    (e : Traverse.Entry V K) :
    (walk (event v) b (es++[e])).val =
      (event v (walk (event v) b es).val e).val := by
  rw [walk_val,List.foldl_append,List.foldl_cons,List.foldl_nil,walk_val]

theorem snoc_time (v : Axis V) (b : Desk V K) (es : List (Traverse.Entry V K))
    (e : Traverse.Entry V K) :
    (walk (event v) b (es++[e])).time = (walk (event v) b es).time +
      (event v (walk (event v) b es).val e).time + 7 := by
  induction es generalizing b with
  | nil =>
    simp only [List.nil_append,walk,bind_time,bind_val,ref_time,ref_val]
    omega
  | cons i ds ih =>
    simp only [List.cons_append,walk,bind_time,bind_val,ref_time,ref_val]
    rw [ih]
    omega

def initial (v : Axis V) (y : Traverse.State V K) (σ : V → V) : Desk V K :=
  ⟨new σ v K,fun i => [i],Chronology.base v.indices y.m y.q⟩

theorem first (v : Axis V) (w : Traverse.Valid (policy s) y a b)
    (z : Cache P y.bank All (blank y) M) (y₀ : Tiny.seats P.mate) :
    Current s P y M [] y M 1 0 (initial v y P.mate) := by
  have c : (new P.mate v K).pool.Nodup := v.nodup.filter _
  refine ⟨Expose.empty w z,Chronology.start (clean_cache z) v s,Readings.start V K,c,?_,?_⟩
  · have t : (new P.mate v K).pool.toFinset = Chronology.seats P.mate := by
      ext i;simp [Chronology.seats,new,v.contains]
    have k := List.toFinset_card_of_nodup c
    rw [t] at k
    exact (initial_count y₀ _).trans_eq (congrArg (_+·) k)
  change (v.indices.map _).length + _ ≤ _
  rw [List.length_map,show v.indices.length = Fintype.card V from v.length_eq,
    List.length_nil]
  have h := count_le y.m
  omega
end
end FastLDMI.Tier.Readings
