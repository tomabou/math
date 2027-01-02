import NR15.Tier.Frame
import NR15.Tier.Known
import NR15.Recursive.Round

/-!
The ordinary terminal rule for the actual marked costs. A greedy
profile of the equality vectors in terminal coordinates suffices.
The support-size estimate justifies exact decoding despite arbitrary
signed costs on the zero columns.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 Matrix Ordinary Sum NR53.Skew NR15.Recursive Set
variable {F W D U L J : Type} [Field F] [Fintype W] [DecidableEq W]
  [LinearOrder D] [Fintype U] [DecidableEq U]
  {x : Input F} {K : Matrix (B x) W F} {f : B x ⊕ W → F}
  {leg : Y x → B x ⊕ W}

def score (x : Input F) (T : Labels x) : ℤ := -cost (even x).weight T

def marked (x : Input F) (z : P x → Bool) :=
  workCost (scaled (even x).rows (even x).weight) z

def charge (x : Input F) (z : P x → Bool) (T : Labels x) : ℤ :=
  2*(cost (marked x z) T - cost (marked x z) (seedSet x))

def decodedScore (x : Input F) (z : P x → Bool) (d : ℤ) :=
  -decoded (even x).rows (cost (marked x z) (seedSet x)) d

theorem live_score (h : 0 < black x) (z : P x → Bool) (T : Labels x)
    (n : family K f leg T ≠ 0) : decodedScore x z (charge x z T) = score x T :=
  congrArg Neg.neg (decoded_exact _ _ _ _ (family_small h T n))

theorem score_mono (x : Input F) (z : P x → Bool) : Antitone (decodedScore x z) :=
  fun _ _ h => neg_le_neg (decoded_mono _ _ h)

variable {E : (U → F) →ₗ[F] (Option (Site x) → F)}
  {R : (Option (Site x) → F) →ₗ[F] (U → F)}
  {u : Labels x → U → F} {a : U → ℤ} {z : P x → Bool}
  {key : Labels x → D} {l : L → Labels x}

theorem terminal_profile (p : Represents x K f leg (locY x))
    (ret : ∀ y, R (E (u y)) = u y)
    (rsp : ∀ y, Response F (Model x y) (E (u y)))
    (lo : Lower a (charge x z) u) (ht : Hits a (charge x z) u)
    (inj : Function.Injective key) (ord : ∀ y t, key y < key t → charge x z y ≤ charge x z t) :
    greedy F (equalPart a (charge x z) u) key = greedy F (family K f leg) key := by
  rw [greedy_equalPart inj lo ht ord]
  have q : ∀ y, ∃ t : F, t ≠ 0 ∧ family K f leg y =
      t • embed (contactMatrix x) (white x) (probe x) ((E ∘ u) y) :=
    fun y => family_lift p y (rsp y)
  rw [embed_greedy q key, greedy_map_of_left E R ret]

theorem terminal_complete (h : 0 < black x) (p : Represents x K f leg (locY x))
    (ret : ∀ y, R (E (u y)) = u y)
    (rsp : ∀ y, Response F (Model x y) (E (u y)))
    (lo : Lower a (charge x z) u) (ht : Hits a (charge x z) u)
    (inj : Function.Injective key) (ord : ∀ y t, key y < key t → charge x z y ≤ charge x z t)
    (labels : greedy F (equalPart a (charge x z) u) key ⊆ range l)
    (d : ℤ) :
    above F (wanted K f leg ∘ l) (score x ∘ l) d = above F (wanted K f leg) (score x) d := by
  rw [terminal_profile p ret rsp lo ht inj ord] at labels
  let w := decodedScore x z ∘ charge x z
  have hw : ∀ y, wanted K f leg y ≠ 0 → w y = score x y :=
    fun y n => live_score h z y (K := K) (f := f) (leg := leg)
      (fun e => n (by rw [wanted, Function.comp_apply, e, map_zero]))
  have hm : ∀ j, (wanted K f leg ∘ l) j ≠ 0 → (w ∘ l) j = (score x ∘ l) j :=
    fun j => hw (l j)
  rw [← above_of_reweight F hw, ← above_of_reweight F hm]
  exact complete_of_contains ((greedy_map_subset (report F (white x) leg) _ key).trans labels)
    (fun y t e => score_mono x z (ord y t e)) d

theorem terminal_tiers (h : 0 < black x) (p : Represents x K f leg (locY x))
    (ret : ∀ y, R (E (u y)) = u y)
    (rsp : ∀ y, Response F (Model x y) (E (u y)))
    (lo : Lower a (charge x z) u) (ht : Hits a (charge x z) u)
    (inj : Function.Injective key) (ord : ∀ y t, key y < key t → charge x z y ≤ charge x z t)
    (labels : greedy F (equalPart a (charge x z) u) key ⊆ range l)
    {v : L → B x ⊕ W → F} {j : J → L}
    (sc : ∀ i, ∃ t : F, t ≠ 0 ∧ v i = t • wanted K f leg (l i))
    (pick : Tiers F v (score x ∘ l) j) :
    Tiers F (wanted K f leg) (score x) (l ∘ j) := by
  apply Tiers.of_complete _ (terminal_complete h p ret rsp lo ht inj ord labels)
  exact (Tiers.rescale_iff sc).mp pick

end NR15.Tier.Builder
