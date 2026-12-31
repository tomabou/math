import Rank2.Online.Address
import Rank2.Forest.Pointers
import Rank2.Forest.Label
import Rank2.Forest.Terminal

/-!
# Discovering the new active sites on a pivot panel
Each newly active site is assigned an actual nonzero terminal entry.
Old entries have already been protected by the common guard list.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal
open scoped Classical

variable {m p n w h : ℕ} {K : Type} [Field K] {Y : Memory m p}
    {D E : Support m} {R : EntryTable m p K} {e : Fin n → Fin p}

def Panel (D : Support m) (R : EntryTable m p K) (e : Fin n → Fin p) :=
  ∀ i, D i = false → BlockLive R i → BlockLive (R.submatrix id e) i

theorem Panel.full (R : EntryTable m p K) : Panel (fun _ => false) R id :=
  fun _ _ h => h

theorem Panel.of_space {I : Type} [Fintype I] [DecidableEq I]
    {N : Matrix I (Fin p) K} {q : I → Fin p} {σ : I ≃ Fin n} {M : EntryTable m p K}
    (hr : Space.Reduced q N) (hs : Space.Spans N (R-M))
    (hz : ∀ i, D i = false → ∀ j c, M (i,j) c = 0) :
    Panel D R (q ∘ σ.symm) := by
  rintro i hi ⟨j,c,hc⟩
  obtain ⟨k,hk⟩ := Space.nonzero_pivot hr hs (hz i hi j) ⟨c,hc⟩
  exact ⟨j,σ k,by simpa using hk⟩

theorem Panel.mono (hp : Panel E R e) (hd : Inside E D) : Panel D R e :=
  fun i hi => hp i (by cases he : E i; rfl; rw [hd i he] at hi; contradiction)

structure Expansion (m p : ℕ) where
  region : Support m
  pins : Pointers region p

namespace Expansion

abbrev Found (m n : ℕ) := Fin m → Option (Fin 2 × Fin n)

def scan (f : Found m n) (E : Support m) : Support m :=
  fun i => E i || (f i).isSome

def extend (s : Pointers E p) (e : Fin n → Fin p) (f : Found m n) : Expansion m p where
  region := scan f E
  pins.spot := fun i hi =>
    if he : E i = true then s.spot i he
    else
      let t := (f i).get (by simpa [scan,he] using hi)
      (t.1,e t.2)

structure Correct (R : EntryTable m p K) (L : Expansion m p) : Prop where
  valid : L.pins.Valid R
  inactive : ∀ i, L.region i = false → ∀ j c, R (i,j) c = 0

variable {s : Pointers E p} {f : Found m n} {L : Expansion m p}

theorem Correct.contains {v : Probe p K} (hl : Correct R L) (hy : Live D (R*v)) :
    Inside D L.region := by
  intro i hi
  cases he : L.region i
  · obtain ⟨j,c,hc⟩ := block_input v (hy i hi)
    exact (hc (hl.inactive i he j c)).elim
  · rfl

theorem Correct.live (hl : Correct R L) {v : Probe p K}
    (hv : Distinct R v) : Live L.region (R*v) :=
  fun i hi => hv i ⟨_,_,hl.valid i hi⟩

variable [DecidableEq K]

def found (R : EntryTable m p K) (e : Fin n → Fin p) (f : Found m n) :=
  ∀ i, Flows.Taken (fun a : Fin 2 × Fin n => decide (R (i,a.1) (e a.2) ≠ 0))
    (Online.ordered Finset.univ) (f i)

theorem extended (hp : Panel E R e) (hs : s.Valid R) (hf : found R e f) :
    Correct R (extend s e f) := by
  constructor
  · intro i hi
    simp only [extend]
    split
    · apply hs
    · next he =>
      have hh := hf i
      have hk : (f i).isSome := by simpa [extend,scan,he] using hi
      obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp hk
      rw [ht,Flows.Taken] at hh
      simpa [ht] using of_decide_eq_true hh.2
  · intro i hi j c
    by_contra hn
    simp only [extend,scan,Bool.or_eq_false_iff,Option.isSome_eq_false_iff] at hi
    obtain ⟨u,k,hk⟩ := hp i hi.1 ⟨j,c,hn⟩
    have hh := hf i
    rw [Option.isNone_iff_eq_none.mp hi.2,Flows.Taken] at hh
    have he := hh (u,k) (by simp)
    exact (by simpa using he : R (i,u) (e k) = 0) |> fun he => hk he

variable {A : Wire} {g : Gauge K} {x : A K}
    {r : Bank A (Line m) (Fin n)}

def detect (s : Pointers E p) (e : Fin n → Fin p) (r : Bank A (Line m) (Fin n)) :
    Select A (Expansion m p) :=
  (Flow.collect fun i =>
    Flow.first (fun a : Fin 2 × Fin n => Branch.nz (r (i,a.1) a.2))
      (Online.ordered Finset.univ)).bind fun f => .label (extend s e f)

theorem detected (hp : Panel E R e) (hs : s.Valid R)
    (hr : Delivers g r x (R.submatrix id e) w h) :
    Selects g (detect s e r) x (Correct R) (m*(2*n*(w+4))) h := by
  have ht := Selects.collect (g := g) (a := x) (h := h) (v := fun _ => 2*n*(w+4))
    (U := fun i => Flows.Taken (fun a : Fin 2 × Fin n => decide (R (i,a.1) (e a.2) ≠ 0))
      (Online.ordered Finset.univ))
    (F := fun i => Flow.first (fun a : Fin 2 × Fin n => Branch.nz (r (i,a.1) a.2))
      (Online.ordered Finset.univ)) (fun i => by
        have hh := Selects.first (l := Online.ordered (Finset.univ : Finset (Fin 2 × Fin n)))
          (q := fun a => Branch.nz (r (i,a.1) a.2))
          (F := fun a => decide (R (i,a.1) (e a.2) ≠ 0))
          (fun a _ => Branch.nz_meets (hr (i,a.1) a.2))
        simpa only [Online.length_ordered,Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
          using hh)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  exact ht.map fun _ hf => extended hp hs hf

end Expansion
end Rank2.Forest
