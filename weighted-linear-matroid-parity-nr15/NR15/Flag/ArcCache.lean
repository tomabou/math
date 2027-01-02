import NR15.Flag.ArcTotal
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 480000
noncomputable section
namespace NR15.Canvas.Arc
open NR53 NR53.Nested NR53.Nested.Grove Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r l d : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F} {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}
  {H : ι → ℕ} {u : Ids}

def nil (F : Type) [Field F] : Result F :=
  ((Canvas.blank F,fun _ => 0),fun _ _ => 0)

def cache (z : Grove.Request F) :=
  scan (fun _ => nil F) (fun t a => store a (z.1.roots.2 t) (block (packet z t)))

theorem cached {z₀ : Grove.Request F} (a : t < n) (b : n ≤ z₀.1.roots.1) :
    cache z₀ n (z₀.1.roots.2 t) = block (packet z₀ t) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change store (cache z₀ n) (z₀.1.roots.2 n) (block (packet z₀ n)) _ = _
    by_cases u : t = n
    · rw [u,store_same]
    · rw [store_other _ _ (fun h => u (root_inj (a.trans_le b) b h)),ih (by omega) (by omega)]

theorem pay_cache (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Grove.Request F) (g : ∀ i, Short (z i).1 (H i)) :
    Paid F (fun i => load (z i)) (fun i => cache (z i) (z i).1.roots.1)
      (fun i => Arc.invoice s (z i).1 (H i)) := by
  let n := fun i => (z i).1.roots.1
  let h := fun i => cache (z i)
  let U := fun i => units s (z i).1
  let T := fun i => Arc.invoice s (z i).1 (H i)
  let x := fun i => load (z i)
  have b : Budget T := fun i =>
    (enough (fun i => (z i).1) i).trans (Arc.area ..)
  have a := Fixed.var (F:=F) (X:=Grove.Loaded F)
  have q : Fixed F (fun _ : Grove.Loaded F => nil F) := by unfold nil Canvas.blank; circuit
  have c : ∀ i j, j < n i → 1 ≤ U i j :=
    fun _ _ _ => (le_add_of_nonneg_left (by positivity)).trans ((piece_min ..).trans (least ..))
  refine Paid.amortized (n:=n) (s:=h) (U:=U) b c 1
    (fun i => by rw [Nat.cast_one,one_mul]; exact units_total (g i) hs.le) (a.snd.snd.fst.paid x b)
    (q.empty.paid x b) ?_
  let y := fun j : Tick n => ((x j.1,j.2.val),h j.1 j.2.val)
  have l : Budget (fun j : Tick n => U j.1 j.2.val) := fun j => c _ _ j.2.isLt
  have u := Paid.input (F:=F) (a:=y) (T:=fun j => U j.1 j.2.val)
  have v := u.fst.seq (pay_packet P hs (fun j : Tick n => z j.1)
    (fun j => j.2.val) (fun j => j.2.isLt))
  have k := Fixed.var (F:=F) (X:=((Grove.Loaded F × ℕ) × Mem (Result F)) × Result F)
  exact (u.pair v).thenFixed
    (k.fst.snd.put (k.fst.fst.fst.snd.snd.snd.get k.fst.fst.snd) k.snd) l



end NR15.Canvas.Arc

