import WLMI.ProductBits.Rows

/-!
# Arbitrary partial traversals of the powered maps

The depth charged to one send is at most N+1, including every partial
dot product. A run of R layers on d digits adds d R (N+1) levels.
The bound is independent of the entries produced by earlier layers.
-/
noncomputable section
namespace WLMI.ProductBits
open WLMI.PivotBits WLMI.Height WLMI.Design WLMI.Design.Power
variable {K : Type} [Field K] [DecidableEq K] {P N H M T R d s a b t : ℕ}
    {g : Gauge K} {S C : K → Prop} {v : Vec K P} {A : Book K N}
    {hn : 0 < N} {hp : 0 < P}

def layers (hn : 0 < N) (hp : 0 < P) (H s T : ℕ) (A : Book K N)
    (v : Vec K P) (xs : List (Fin R)) :=
  xs.foldr (fun i z => send hn hp H s T (A (addr hn i.val)) z) v

theorem layers_gate (hn : 0 < N) (hp : 0 < P) (H s T : ℕ)
    (hv : ∀ i, Gate S C t (v i)) (ha : ∀ i j k, C (A i j k)) (xs : List (Fin R)) :
    ∀ q, Gate S C (t+xs.length*(N+1)) (layers hn hp H s T A v xs q) := by
  induction xs with
  | nil => simpa only [layers,List.foldr_nil,List.length_nil,zero_mul,add_zero] using hv
  | cons i xs ih =>
    intro q
    rw [List.length_cons,Nat.succ_mul,← add_assoc]
    exact signal_gate (hp:=hp) ih (dispatch_ok hn P H s T (ha (addr hn i.val)))
      _ (.returned q)

theorem chain_gate (hn : 0 < N) (hp : 0 < P) (H s T R : ℕ)
    (hv : ∀ i, Gate S C t (v i)) (ha : ∀ i j k, C (A i j k)) :
    ∀ q, Gate S C (t+R*(N+1)) (executeChain hn hp H s T R A v q) := by
  simpa only [layers,executeChain,List.length_finRange] using
    layers_gate hn hp H s T hv ha (List.finRange R)

def digits (hn : 0 < N) (hp : 0 < P) (H M T R : ℕ)
    (A : Book K N) (v : Vec K P) (k : ℕ) :=
  iterate (digitStep hn hp H T R A) (M,v) k

theorem digits_gate (hn : 0 < N) (hp : 0 < P) (H M T R : ℕ)
    (hv : ∀ i, Gate S C t (v i)) (ha : ∀ i j k, C (A i j k)) (k : ℕ) :
    ∀ q, Gate S C (t+k*(R*(N+1))) ((digits hn hp H M T R A v k).2 q) := by
  induction k with
  | zero => simpa only [digits,iterate,zero_mul,add_zero] using hv
  | succ k ih =>
    rw [Nat.succ_mul,← add_assoc]
    exact chain_gate hn hp H (digits hn hp H M T R A v k).1 T R ih ha

/-- All traversed values, at arbitrary digit boundaries and during a
partial row job in any layer of any digit. By allowing an arbitrary
list of completed layers of bounded length we include each suffix of
the fold used by the actual command. -/
inductive During (hn : 0 < N) (hp : 0 < P) (H M R d : ℕ) (A : Book K N)
    (v : Vec K P) : K → Prop
  | checkpoint (k : ℕ) (hk : k ≤ d) (q) :
      During hn hp H M R d A v ((digits hn hp H M (H^d*M) R A v k).2 q)
  | partialRow {x : K} (k : ℕ) (hk : k < d) (xs : List (Fin R))
      (hx : xs.length < R) (i : Fin R)
      (h : let y := digits hn hp H M (H^d*M) R A v k
           Signal hp (layers hn hp H y.1 (H^d*M) A y.2 xs)
             (dispatch hn P H y.1 (H^d*M) (rows H (A (addr hn i.val)))) x) :
      During hn hp H M R d A v x
  | output (q) : During hn hp H M R d A v (amplify hn hp H M R d A v q)

theorem during_gate (hn : 0 < N) (hp : 0 < P) (H M R d : ℕ)
    (hv : ∀ i, Gate S C t (v i)) (ha : ∀ i j k, C (A i j k)) :
    ∀ x, During hn hp H M R d A v x → Gate S C (t+d*(R*(N+1))) x := by
  intro x hx
  have hg := digits_gate hn hp H M (H^d*M) R hv ha
  cases hx with
  | checkpoint k hk q =>
    exact (hg k q).mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
  | partialRow k hk xs hx i h =>
    let y := digits hn hp H M (H^d*M) R A v k
    have hl := layers_gate hn hp H y.1 (H^d*M) (hg k) ha xs
    apply (signal_gate hl (dispatch_ok hn P H y.1 (H^d*M) (ha (addr hn i.val))) _ h).mono
    have h₁ := Nat.mul_le_mul_right (N+1) hx
    have h₂ := Nat.mul_le_mul_right (R*(N+1)) hk
    rw [Nat.succ_mul] at h₁ h₂
    omega
  | output q => exact hg d q

def mapCost (g : Gauge K) (N R d a b : ℕ) :=
  b + d*(R*(N+1))*(a+g.loss+1)

theorem during_height (hn : 0 < N) (hp : 0 < P) (H M R d : ℕ)
    (hv : Joint g (Entries v) b) (hc : Joint g C a) (ha : ∀ i j k, C (A i j k)) :
    Joint g (During hn hp H M R d A v) (mapCost g N R d a b) := by
  unfold mapCost
  apply hv.advance hc
  simpa only [zero_add] using
    during_gate (v:=v) (S:=Entries v) (t:=0) hn hp H M R d (fun i => .read ⟨i,rfl⟩) ha

theorem during_output
    (h : Joint g (During hn hp H M R d A v) b) :
    Joint g (Entries (amplify hn hp H M R d A v)) b := by
  apply h.sub
  rintro _ ⟨i,rfl⟩; exact .output i

end WLMI.ProductBits
