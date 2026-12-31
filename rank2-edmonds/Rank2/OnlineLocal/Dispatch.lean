import Rank2.OnlineLocal.Loops
import Rank2.Internal.PeelLabel

/-! Find the label of an address by following the selected half at
each comparison. Powers of two are generated once by doubling. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.PeelRun
open Online Peel Large
variable {W : Wire} {c a n : ℕ}

@[macro_inline] def half {p : Code W Index} (e : EC p c a) (hc : a+32 ≤ c) (l : List ℕ) :
    ∀ b, l = Sparse.cuts l.length → EF (Dispatch.lookup p l.length b) c 1 :=
  traverse (P:=fun l : List ℕ => ∀ b, l = Sparse.cuts l.length →
    EF (Dispatch.lookup p l.length b) c 1) (fun _ b _ => EF.ret b) (fun k l ih b hl => by
      have ht : k = 2^l.length ∧ l = Sparse.cuts l.length := by
        simpa only [List.length_cons,Sparse.cuts,List.cons.injEq] using hl
      let r := EC.le (EC.number (b+k) (by omega)) e (by omega)
      let hit := EC.charge (Run.step () 16) (show Charge _ 16 from ⟨le_rfl,rfl⟩) r
      let q := EF'.test (view:=id) hit
        (fun _ => ih () (b+k) ht.2)
        (fun _ => ih () b ht.2) (by omega)
      exact (q.pad (b:=1)).relabel (by rw [List.length_cons,Dispatch.lookup,ht.1])) l

def width (n : ℕ) := Sparse.levels (n-1)

theorem width_eq (n : ℕ) : width n = Nat.log 2 n + 1 := by
  cases n <;> simp [width,Sparse.levels]

@[macro_inline] def dispatch {p : Code W Index} (e : EC p c a) (hc : a+32 ≤ c) (n : ℕ) :
    EF (Dispatch.lookup p (Nat.log 2 n+1) 0) c (18*(width n+1)+2) :=
  let t := Sparse.thresholds (n-1)
  have ht : Charge t (18*(width n+1)) :=
    ⟨(Sparse.thresholds_ok _).2.1, (Sparse.thresholds_ok _).2.2⟩
  have he : t.val = Sparse.cuts (Nat.log 2 n+1) := by
    rw [←width_eq]
    exact (Sparse.thresholds_ok _).1
  have hd : t.val.length = Nat.log 2 n+1 := by rw [he,cuts_length]
  let u := half e hc t.val 0 (by rw [hd,he])
  ((EF'.charge t ht u).pad (b:=18*(width n+1)+2) (by omega)).relabel (by rw [hd])

end Rank2.OnlineLocal.PeelRun
