import Rank2.Prime.WeightSparse

/-! A high-degree round removes at least the chosen number of remaining endpoints. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w : ℕ}
    {A B : Wire} {x : A K} {W : Cells m K}
namespace Weight
open Atomic
variable {i j k v : Fin m} {p : Fin m → Fin m} {z : Fin d → K}
open Rank2.Internal.Star.Scout
open BoolMM
variable {r : Rule} {q : Gate} {L : Library d m} {B₀ : Polynomial ℕ}
open Rank2.Internal.Cut (Packing.Output Packed included mem_included)
variable {S : Set (Fin m)} {n u : ℕ}
variable {y : Bins m K}
variable {next : Code (Deck d m) (Result m)} {l big : ℕ}

def ready (d : ℕ) (v : Fin m) : Code (Grid d m) (GroupW d m) :=
  .pair (.seq .fst .fst) (.addr v)

def follow (next : Code (Deck d m) (Result m)) (v : Fin m) :
    Code (Both (Grid d m) (Result m)) (Result m) :=
  .cond (.seq .snd .fst) .snd (.seq (.seq .fst (remove d v)) next)

def heavy (o : Fin m) (L : Library d m) (r : Rule)
    (next : Code (Deck d m) (Result m)) (v : Fin m) :=
  ((ready d v).seq (round o L r)).keep (follow next v)

def heavyW (m w l : ℕ) := 1+roundW m w + (1 + (removeW m+l))

theorem follow_ok (h₀ : Small g h z W) (y : Bins m K) (hb : removeH h ≤ big)
    {a : Result m K} (ha : Report r W (Covers r W v) a)
    (hnext : Covers r W v → Yields g next (deck z W (trim W S v)) (Found (r.Bad W)) l big) :
    Yields g (follow next v) ((deck z W S,y),a) (Found (r.Bad W))
      (1+(removeW m+l)) big := by
  let X := (deck z W S,y)
  have h₁ := Cost.snd (A := Grid d m) X (smallResult g a)
  have h₂ := Cost.fst (D := Result m) (h₀.grid S y) a
  have ht := Tests.make h₁.left (show a.1 = true ↔ a.1 = true from Iff.rfl)
  have h₃ : h ≤ big := (le_max_left h (roof frame h)).trans hb
  unfold follow
  refine (Yields.cond (w' := removeW m+l) (h' := big) ht ?_ ?_).weaken (by omega) (by simp)
  · intro he
    exact ⟨a,h₁.weaken (Nat.zero_le _) (Nat.zero_le _),ha.1,fun e => (by simp [he] at e)⟩
  intro he
  have h₄ := ha.2 (by simpa using he)
  exact (Yields.seq (h₂.seq (remove_ok h₀ S v y)) (hnext h₄)).weaken
    (by omega) (by omega)

theorem heavy_ok (h₀ : Small g h z W) (hw : Standard W) (hs : Straight W)
    (hr : r.Assumes W) (o v : Fin m) (hl : Correct L w B₀) (hb : removeH h ≤ big)
    (hb' : roundH m h B₀ ≤ big) (y : Bins m K)
    (hnext : Covers r W v → Yields g next (deck z W (trim W S v)) (Found (r.Bad W)) l big) :
    Yields g (heavy o L r next v) (deck z W S,y) (Found (r.Bad W)) (heavyW m w l) big := by
  have h₁ := (Cost.fst (D := Bins m) (h₀.deck S) y).left
  have h₂ := h₁.pair (Cost.addr g (A := Grid d m) (deck z W S,y) v)
  obtain ⟨a,ha,he⟩ := round_ok h₀ hw hs hr o v hl
  have h₃ : h ≤ big := (le_max_left h (roof frame h)).trans hb
  exact (Yields.keep (h₂.seq ha) (follow_ok h₀ y hb he hnext)).weaken
    (by unfold heavyW;omega) (by omega)

def costly (d n : ℕ) (v : Fin m) : Code (Grid d m) Flag :=
  .le (.number n) (.seq (.atIdx .snd v) .fst)

def decide (n : ℕ) (o : Fin m) (L : Library d m) (r : Rule)
    (next : Code (Deck d m) (Result m)) : Code (Grid d m) (Result m) :=
  Frag.seek (costly d n) (heavy o L r next) (sparse d n o r)

def roundStep (m w : ℕ) := prepW m + (m*5+heavyW m w 0)

def ceiling (m h : ℕ) (P : Polynomial ℕ) :=
  max (removeH h) (max (roundH m h P) (sparseH h))

theorem decide_ok (h₀ : Small g h z W) (hw : Standard W) (hs : Straight W)
    (hr : r.Assumes W) (o : Fin m) (hl : Correct L w B₀) (hy : Layout W S y)
    (hp : Pending r W S) (hsz : S.ncard ≤ (u+1)*n)
    (hnext : ∀ S' : Set (Fin m), Pending r W S' → S'.ncard ≤ u*n →
      Yields g next (deck z W S') (Found (r.Bad W)) (sparseW m n+l) (ceiling m h B₀)) :
    Yields g (decide n o L r next) (deck z W S,y) (Found (r.Bad W))
      (m*5+heavyW m w (sparseW m n+l)) (ceiling m h B₀) := by
  have ht (v : Fin m) :
      Tests g (costly d n v) (deck z W S,y) (n ≤ (y v).1) 4 (ceiling m h B₀) := by
    have hh := Cost.snd (A := Deck d m) (B := Bins m) (deck z W S)
      (y := y) (g := g) (h := 0) (fun _ => ⟨trivial,fun _ => trivial⟩)
    exact ((Cost.number g (A := Grid d m) (deck z W S,y) n).le (hh.get v).left).weaken
      le_rfl (Nat.zero_le _)
  have hb : removeH h ≤ ceiling m h B₀ := le_max_left ..
  have hb' : roundH m h B₀ ≤ ceiling m h B₀ := le_max_of_le_right (le_max_left ..)
  rw [show m*5 = Fintype.card (Fin m)*(4+1) by simp]
  apply Yields.seek ht
  · intro v hv
    refine heavy_ok h₀ hw hs hr o v hl hb hb' y ?_
    intro hc
    apply hnext _ (hp.trimmed hw hr hc)
    rw [(hy v).1] at hv
    rw [Nat.succ_mul] at hsz
    have hh := size_trim W S v
    omega
  intro hn
  exact (sparse_ok h₀ hp hy o hn).weaken (by unfold heavyW;omega)
    (le_max_of_le_right (le_max_right ..))

end Weight

end Rank2.Prime
