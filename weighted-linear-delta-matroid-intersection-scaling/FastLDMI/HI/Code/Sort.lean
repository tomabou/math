import FastLDMI.HI.Code.Ordering

/-!
# A rank pass as scalar code

The ordinary branch uses the verified histogram and cursor algorithm.
Only malformed ranks can reach the direct double scan.
-/
namespace FastLDMI.HI.Code
open LDMI Finset Sum
variable {T I R : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R]
    (z : Schedule T I R) (K : Type) [Field K] [DecidableEq K]

local notation "W" => V T I R
local notation "N" => size T I R
local notation "Vec" => W → ℕ
local notation "Input" => (Vec) × (Vec)

def cmp :
    Cell z K (fun x : ((Input) × W) × W =>
      precedes x.1.1.1 x.1.1.2 x.2 x.1.2) 300 := by
  let p := (Cell.left z K (Input) W).first W
  let a := (Cell.right z K (Input) W).first W
  let b := Cell.right z K ((Input) × W) W
  let lt := (p.snd.get b .number).binary (p.snd.get a .number) .smaller
  let eq := (p.snd.get b .number).binary (p.snd.get a .number) .same
  let first := (p.fst.get b .number).binary (p.fst.get a .number) .smaller
  exact (lt.or (eq.and first)).cap (of_decide_eq_true rfl)

def directTime : ℕ :=
  visit z.axis.indices (fun _ => 1 + (4 + z.axis.len * (300+6)) + 1 + 1)

def direct :
    Plan z K (fun p : Input => pass p.1 p.2) (fun _ => directTime z) := by
  let prior := Plan.mask .vertex (cmp z K)
  exact Plan.vector .vertex (prior.use (.count .vertex))

def fast :
    Plan z K (fun p : Input => Bins.fast z.axis p.1 p.2)
      (fun p => 1000*(N + peak z p.1 + peak z p.2)) := by
  let k := (Cell.right z K (Vec) (Vec)).plan
  let l := (order z K).first (Vec)
  let h := (histogram z K).last (Vec)
  let n := (maximum z K).last (Vec)
  have valid : ∀ x : Input, ∀ i ∈ Bins.order z.axis x.1, x.2 i ≤ peak z x.2 :=
    fun _ i _ => Bins.le_peak (z.axis.contains i)
  refine ⟨_,.bins k.run l.run h.run n.run valid,fun p => ?_⟩
  have b₁ := k.le p
  have b₂ := l.le p
  have b₃ := h.le p
  have b₄ := n.le p
  have len : (Bins.order z.axis p.1).length ≤ z.axis.len := by
    unfold Bins.order
    exact (List.length_filterMap_le _ _).trans (by rw [List.length_range])
  have a : z.axis.len < N := by rw [axis_len]; exact size.support
  simp only [offsetsTime,distributeTime,visit_const,List.length_range]
  have eq : Bins.peak p.2 z.axis.indices = peak z p.2 := rfl
  omega

def sortTime (r k : Vec) :=
  2000*(N + peak z r + peak z k) + if Bins.check z.axis r then 0 else directTime z

def sort :
    Plan z K (fun p : Input => pass p.1 p.2) (fun p => sortTime z p.1 p.2) := by
  let chk := (check z K).first (Vec)
  apply (chk.branch (fast z K) (direct z K)).fit
  · intro p
    split
    · exact Bins.fast_eq ‹_› _
    rfl
  intro p
  unfold sortTime
  have pos : 0 < N := size.pos
  split <;> omega

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] [Field K] [DecidableEq K] in
theorem peak_bound {r : Vec} (h : ∀ i, r i ≤ N) : peak z r ≤ N := Bins.peak_le fun i _ => h i

omit [Field K] [DecidableEq K] in
theorem sortTime_bound {r k : Vec} (inj : Function.Injective r)
    (small : ∀ i, r i < Fintype.card W) (keys : ∀ i, k i ≤ N) :
    sortTime z r k ≤ 6000*N := by
  have ok := Bins.valid (axis := z.axis) inj (by rw [axis_len]; exact small)
  have a := peak_bound z (r := r) (fun i => (small i).le.trans size.support.le)
  have b := peak_bound z keys
  rw [sortTime,if_pos ok]
  omega

end FastLDMI.HI.Code
