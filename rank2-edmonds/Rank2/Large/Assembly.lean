import Rank2.Large.Order
import Rank2.Large.Pair

/-! Combine the dense mask, the narrow band, and the outer labels.
The thin part is recoloured in its quotient, which avoids having to
choose a basis in every old class. This costs one more call and doubles
the additive error, with no change of exponent. -/
set_option autoImplicit false
set_option exponentiation.threshold 2000
noncomputable section
namespace Rank2.Large.Assemble
open Flow Finset
variable {I E K : Type} [Field K] [DecidableEq K] [DecidableEq I] [Fintype I] [Online.Address I]
  [DecidableEq E] [Fintype E] [Online.Address E] [Online.Numbered E] {q C b i : ℕ} {A : Matrix I E K} {g : Gauge K}
  {S : Finset E} {p : Catalog I E} {G : Ground E} {P : Profile E}

structure Result (q : ℕ) (E : Type) where
  table : Profile E
  key : ℕ
  mid : Fin (q^2+2*key+1) → Finset E
  thin : Fin (q^2+2*key) → Finset E

namespace Result
variable (r : Result q E)

def c := q^2+2*r.key
def inner := smaller r.table q r.key
def outer := sampleAt r.table q r.key
def dense (j : Fin (r.c+2)) := bundle r.table (r.c+2) j ∩ r.inner
def fixed := first r.dense r.mid
def arrangement (i : Fin (r.c+1)) := config r.dense r.mid r.thin i
def outside := used r.thin

structure Valid (G : Ground E) (S : Finset E) : Prop where
  complete : Complete G S q (colours q) r.table
  bound : r.key < q^2
  narrow : (r.outer \ r.inner).card ≤ widthLimit q
  parts : Pieces G S r.inner r.outer (2*Paint.error q) r.dense r.mid r.thin

variable {r}

omit [Fintype E] [Online.Address E] [Online.Numbered E] in
theorem Valid.count (hr : r.Valid G S) : r.c+1 < colours q := (key_bound hr.bound).2

omit [Fintype E] [Online.Address E] [Online.Numbered E] in
theorem Valid.rank (hr : r.Valid G S) (hq : 0 < q) (he : S.card ≤ 2*q^400) :
    G.r r.outer ≤ 2*q^398 + Paint.error q :=
  hr.complete.rank_le hq he hr.bound

omit [Online.Address E] [Online.Numbered E] in
theorem Valid.retained {G' : Ground E} (hr : r.Valid G S)
    (hp : ∀ i < colours q, Pack G' S (bundle r.table i)) :
    Kept G G' S (colours q) (2*Paint.error q) := by
  have hk := Kept.of_near (T := cutAt r.table) hr.complete hp
  intro i hi
  exact (hk i hi).trans (Nat.add_le_add_left (by omega) _)

end Result

omit [Fintype E] [Online.Address E] [Online.Numbered E] in
theorem result_of_near (hp : Complete G S q (colours q) P)
    (hi : i < q^2) (hn : (sampleAt P q i \ smaller P q i).card ≤ widthLimit q)
    {T : Fin (q^2+2*i+1) → Finset E} {D : Fin (q^2+2*i) → Finset E}
    {Y Z : Finset E}
    (ht : Near (G.contract (smaller P q i)) (sampleAt P q i \ smaller P q i)
      (Paint.error q) T Y)
    (hd : Near (G.contract (sampleAt P q i)) (S \ sampleAt P q i) (Paint.error q) D Z) :
    (Result.mk (q := q) P i T D).Valid G S := by
  have hl := hp.left hi
  have hr := hp.right hi
  obtain ⟨D',hD,_,hs⟩ := thin_cover hl
  have hN := (hD.weak Z).trans hd.gap
  exact ⟨hp,hi,hn,inter_subset_left,hl.subset,
    hr.feasible.inside _,ht.feasible,hd.feasible,(dense_cover hl hr).trans
      (Nat.add_le_add_left (show 2*Paint.error q ≤ 2*(2*Paint.error q) by omega) _),
    fun J hJ => ((hJ.weak Y).trans ht.gap).trans
      (Nat.add_le_add_left (show Paint.error q ≤ 2*Paint.error q by omega) _),by
      change (S \ sampleAt P q i).card ≤ total D + 2*Paint.error q
      omega⟩

def finish (p : Catalog I E) (P : Profile E) (q i : ℕ) (S : Finset E) :
    Flow (Mat I E) (Mat I E) (Result q E) :=
  let B := sampleAt P q i
  let n := q^2+2*i
  (fields P q i S).bind fun (X,Y,Z) =>
    (inQuotient p X Y (n+1)).bind fun (T,_) =>
      (inQuotient p B Z n).map fun d => ⟨P,i,T,d.1⟩

def finishCost (q e : ℕ) := fieldCost e + (q^910+q^1093 + (q^910+q^1093))

omit [Online.Address I] [Online.Numbered E] in
theorem finish_spec (hp : Valid q C p) (ha : Small g b A)
    (hP : Complete (cols A) S q (colours q) P) (hi : i < q^2)
    (hn : (sampleAt P q i \ smaller P q i).card ≤ widthLimit q) :
    ∃ R, R.Valid (cols A) S ∧ Holds (finish p P q i S) (height g) A A R
      (finishCost q (Fintype.card E)) (twoPeak q C b) := by
  have hle := (key_bound hi).2.le.trans (colours_le hp.dims.big)
  have hw := fields_spec (height g) (W := Mat I E) A P q i S
  obtain ⟨T,Y,hT,h₁⟩ := inQuotient_spec hp ha (smaller P q i)
    (sampleAt P q i \ smaller P q i) hle
  obtain ⟨D,Z,hD,h₂⟩ := inQuotient_spec hp ha (sampleAt P q i)
    (S \ sampleAt P q i) (Nat.le_of_succ_le hle)
  unfold finish
  exact ⟨_,result_of_near hP hi hn hT hD,
    Holds.weaken (Holds.bind hw (Holds.bind h₁ (h₂.map _))) le_rfl (by omega)⟩

def program (p : Catalog I E) (q : ℕ) (S : Finset E) :
    Flow (Mat I E) (Mat I E) (Result q E) :=
  (profiles p S (colours q)).bind fun P =>
    (selectPair P q).bind fun i => finish p P q i S

def peak (q C b : ℕ) := Paint.peak q b + twoPeak q C b

theorem assembly_cost {e : ℕ} (hq : 2000 ≤ q) (he : e ≤ 2*q^400) :
    colours q * (q^1093+1) + (selectCost q e + finishCost q e) ≤ q^1096 := by
  have hq' : 1 ≤ q := by omega
  have hc : Mono q (colours q) 4 2 := colours_le hq
  have hv : Mono q e 2 400 := he
  have hf : Mono q (fieldCost e) 128 400 :=
    (hv.times 20).add ((hv.times 22).add (hv.times 22))
  have hx := (Mono.power q 910).sum (Mono.power q 1093) hq'
  have ht : Mono q (finishCost q e) 132 1093 := hf.sum (hx.add hx) hq'
  have hs : Mono q (selectCost q e) 50 402 :=
    (Mono.power q 2).mul ((hv.times 23).sum (Mono.const q 4) hq')
  have hu : Mono q (colours q * (q^1093+1) + (selectCost q e + finishCost q e)) 190 1095 :=
    (hc.mul ((Mono.power q 1093).sum (Mono.const q 1) hq')).sum (hs.sum ht hq') hq'
  exact hu.shift (by omega)

omit [Online.Address I] [Online.Numbered E] in
theorem program_spec (hp : Valid q C p) (ha : Small g b A) (S : Finset E) :
    ∃ R, R.Valid (cols A) S ∧ Holds (program p q S) (height g) A A R
      (q^1096) (peak q C b) := by
  have hq := hp.dims.big
  have he := hp.dims.labels
  obtain ⟨P,hP,ht⟩ := profiles_spec hp ha S (colours_le hq)
  obtain ⟨i,hi,hn,hs⟩ := selectPair_spec (height g) (W := Mat I E)
    A hP (by omega) ((card_le_univ S).trans he)
  obtain ⟨R,hR,hw⟩ := finish_spec hp ha hP hi hn
  exact ⟨R,hR,Holds.weaken (Holds.bind ht (Holds.bind hs hw))
    (assembly_cost hq he) (by unfold peak; omega)⟩

end Rank2.Large.Assemble
