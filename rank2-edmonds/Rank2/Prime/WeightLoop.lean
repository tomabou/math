import Rank2.Prime.WeightDrop

/-! The elimination loop, including the one-shot sparse scan. -/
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

def loop (n : ℕ) (o : Fin m) (L : Library d m) (r : Rule) :
    ℕ → Code (Deck d m) (Result m)
  | 0 => word false o o o
  | u+1 => .keep (prepare d m) (decide n o L r (loop n o L r u))

theorem loop_ok (h₀ : Small g h z W) (hw : Standard W) (hs : Straight W)
    (hr : r.Assumes W) (o : Fin m) (hl : Correct L w B₀)
    (hp : Pending r W S) (hsz : S.ncard ≤ u*n) :
    Yields g (loop n o L r u) (deck z W S) (Found (r.Bad W))
      (sparseW m n + u*roundStep m w) (ceiling m h B₀) := by
  induction u generalizing S with
  | zero =>
    refine ⟨_,(word_ok g (A := Deck d m) (deck z W S) false o o o).weaken
      (by unfold sparseW sweepW;omega) (Nat.zero_le _),fun he => Bool.noConfusion he,?_⟩
    intro _ i j k hb
    have hn : 0 < S.ncard := (Set.ncard_pos ..).mpr ⟨i,(hp hb).1⟩
    omega
  | succ u ih =>
    obtain ⟨y,hy,he⟩ := prepare_ok h₀ S
    have hd := decide_ok h₀ hw hs hr o hl he hp hsz (fun _ => ih)
    exact (Yields.keep hy hd).weaken
      (by rw [Nat.succ_mul]; unfold roundStep heavyW;omega)
      (by unfold ceiling removeH;omega)

def start (d m : ℕ) : Code (WeightInput d m) (Deck d m) :=
  .pair .arg (.tab fun _ => .flag true)

def run (n u : ℕ) (o : Fin m) (L : Library d m) (r : Rule) : WeightCode d m :=
  .seq (start d m) (loop n o L r u)

def total (m n u w : ℕ) := m*3 + (sparseW m n + u*roundStep m w)

theorem run_ok (h₀ : Small g h z W) (hw : Standard W) (hs : Straight W)
    (hr : r.Assumes W) (o : Fin m) (hl : Correct L w B₀)
    (hn : m ≤ u*n) :
    Yields g (run n u o L r) (z,W) (Found (r.Bad W)) (total m n u w)
      (ceiling m h B₀) := by
  have hp : Pending r W Set.univ := fun _ _ _ _ => ⟨trivial,trivial⟩
  have hsz : (Set.univ : Set (Fin m)).ncard ≤ u*n := by simpa using hn
  have ht : Cost g (start d m) (z,W) (deck z W Set.univ) (m*3) h := by
    have h₁ := Cost.arg (g := g) (h := h) (A := WeightInput d m)
      (x := (z,W)) ⟨h₀.alphabet.2,h₀.data⟩
    have h₂ := Cut.tab_mask (S := (Set.univ : Set (Fin m))) fun i =>
      Tests.make (Cost.flag g (A := WeightInput d m) (z,W) true) (by simp)
    exact (h₁.pair h₂).weaken (by omega) (by omega)
  exact (Yields.seq ht (loop_ok h₀ hw hs hr o hl hp hsz)).weaken le_rfl
    (by unfold ceiling removeH;omega)

theorem correct (o : Fin m) (hl : Correct L w B₀) (r : Rule) (hn : m ≤ u*n)
    {P : Polynomial ℕ} (hh : ∀ h, ceiling m h B₀ ≤ P.eval (h+d+m)) :
    WeightCorrect r (run n u o L r) (total m n u w) P := by
  intro K _ _ g h z W _ hz hW hw hs hr
  exact (run_ok ⟨hz,hW⟩ hw hs hr o hl hn).weaken le_rfl (hh h)

end Weight

end Rank2.Prime
