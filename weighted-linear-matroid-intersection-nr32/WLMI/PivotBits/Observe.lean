import WLMI.PivotBits.Delayed
import WLMI.Blocking.EpochPhase

/-!
# Every outcome of the actual wide search

A rejected pop is a no-op. If the final save cannot fit, the pending
records are discarded. We retain a witness for the previous saved base
as well as for the current journal. The allocated dimension bounds the
length of the relevant histories even when the search is unsuccessful.
-/
noncomputable section
namespace WLMI.PivotBits.Wide
open WLMI.Panel WLMI.Model WLMI.Epoch WLMI.Height
open WLMI.Flag (Alphabet)
variable {K : Type} [Field K] {n d k l τ m s b h j r t χ : ℕ}
    {w A : Base K n d} {z : Journal K n d k} {g : Gauge K}

def Saved (w : Base K n d) (k : ℕ) (A : Base K n d) (s : ℕ) : Prop :=
  Space A s ∧ ∃ p ≤ d, p ≤ s ∧ Steps w k (Panel.empty k A) p

structure Safe (w : Base K n d) (z : Journal K n d k) : Prop where
  buffer : Buffered z
  saved : Saved w k z.B.1 z.s
  trace : ∃ p ≤ d, p ≤ span z ∧ Steps w k z.B p

theorem begin_safe (hk : 0 < k) (hs : Saved w k A s) :
    Safe w (beginAt k A s) := by
  obtain ⟨p,hp,ha,ht⟩ := hs.2
  exact ⟨initial hk hs.1,hs,p,hp,ha.trans (Nat.le_add_right ..),ht⟩

theorem fresh_saved (hs : Space w s) : Saved w k w s :=
  ⟨hs,0,Nat.zero_le _,Nat.zero_le _,.start⟩

theorem Safe.height (hz : Safe w z) (hb : Joint g (BaseCells w) b) :
    Joint g (Values z.B) (cost g n d k b d) := by
  obtain ⟨p,hp,_,ht⟩ := hz.trace
  have h : p ≤ 2*d := by omega
  have x := (ht.factors hb).mono
    (Nat.add_le_add_left (Nat.mul_le_mul_right (stepCost g (chartCost g n d b)) h) b)
  have y := (ht.records hb h).mono
    (Nat.mul_le_mul_right (recordRate g k (chartCost g n d b) b (2*d)) h)
  exact (x.both y).both ((joint_cells _).mpr (ht.table hb))

variable [DecidableEq K] {H : Press K l n d k τ} {α : Alphabet K l}

theorem Safe.put (hz : Safe w z) (hf : Exact H α) (hk : 0 < k)
    {i : Fin n} {e : Fin (n+n)} (hp : permitted z i e = true) (v : ℕ) :
    Safe w (Panel.put H hk α z i e v) := by
  obtain ⟨p,_,hl,ht⟩ := hz.trace
  obtain ⟨hb,hr⟩ := buffered_put hz.buffer hp ht hk v hf
  have hs : span z + 2 ≤ d := (permit_iff.mp hp).1
  have htr : ∃ j ≤ d, j ≤ span (Panel.put H hk α z i e v) ∧
      Steps w k (Panel.put H hk α z i e v).B j := by
    rw [span_put]
    rcases hr with hr|hr
    · exact ⟨p+1,by omega,by omega,hr⟩
    · exact ⟨p+2,by omega,by omega,hr⟩
  refine ⟨hb,?_,htr⟩
  unfold Panel.put Panel.roll at htr hb ⊢
  by_cases hr : (entry hk z i e v).count = k
  · rw [ite_eq_left hr] at hb htr ⊢
    obtain ⟨p,hp,hl,ht⟩ := htr
    exact ⟨hb.room,p,hp,by simpa only [span,Journal.s,Journal.count,mul_zero,add_zero] using hl,ht⟩
  · rw [ite_eq_right hr]; exact hz.saved

theorem Safe.close (hz : Safe w z) (hf : Exact H α) (v : Portal.Header n) :
    let q := Epoch.close H (α,v,z)
    Saved w k q.2.1 q.2.2 := by
  dsimp only [Epoch.close]
  split
  · rename_i hc
    have he := of_decide_eq_true hc
    obtain ⟨p,_,hp,ht⟩ := hz.trace
    obtain ⟨hb,hr⟩ := buffered_clear hz.buffer he ht hf
    have hl : p+1 ≤ z.s+(k+k) := by have := hz.buffer.len; unfold span at hp; omega
    exact ⟨hb.room,p+1,hl.trans he,hl,hr⟩
  · exact hz.saved

variable {v : Walk K n d k} {T : ℕ}

theorem Safe.pop (hv : Safe w v.2) (hk : 0 < k) (u : RunIn K n d k l)
    (hf : Exact H u.1) (a : Layer.Triple n (n+n)) (s : Layer.Stack n (n+n)) :
    Safe w (popRun H hk T u a s v).1.2 := by
  rw [popRun,((checkedCode H hk T).spec _).1,checked]
  split
  · exact hv.put hf hk (by assumption) _
  · exact hv

theorem Safe.unwind (hv : Safe w v.2) (hk : 0 < k) (u : RunIn K n d k l)
    (hf : Exact H u.1) (s : Layer.Stack n (n+n)) :
    Safe w (unwindRun (popRun H hk T u) s v).1.2 := by
  induction s generalizing v with
  | nil => exact hv
  | cons a s ih =>
    rw [unwindRun,addCost]
    exact ih (hv.pop hk u hf a s)

theorem undo_safe (u : RunIn K n d k l) (hv : Safe w u.2.2.2)
    (hk : 0 < k) (hf : Exact H u.1) :
    Safe w ((Panel.undo H hk T).run u).1.2 := by
  simp only [Panel.undo,Cmd.run,addCost]
  exact hv.unwind hk u hf u.2.1

end WLMI.PivotBits.Wide
