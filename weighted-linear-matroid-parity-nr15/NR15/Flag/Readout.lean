import NR15.Flag.Deposit
import NR53.RemapAll

/-! Fast expansion of an actual physical archive using its normalized
columns. No root padding slots are billed as genuine shears. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Flag.Readout
open NR53 Contacts Remap PartialMove Nested
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Work F} {h s : ℕ} {δ : ℝ}

def request (x : Work F) (h : ℕ) : Contact.Request F := (x.input,h,x.count)
def bill (δ : ℝ) (x : Work F) (h s : ℕ) := Contact.price δ (request x h) s

structure Room (x : Work F) (h s : ℕ) : Prop where
  cap : Panel.Limits h x.count s
  tall : x.size ≤ h*h
  addr : ∀ i < x.count, x.pos (x.pin i) < x.span

theorem Room.fit (v : Room x h s) : Contact.Fit (request x h) s := by
  refine ⟨Work.ready v.addr,v.cap,x.before.le,v.tall,?_⟩
  intro i l _ D
  change change (x.tasks i) D = D
  rw [Work.tasks,tab_out _ _ (show x.count ≤ i from l)]
  funext j k
  simp [change,vec,Work.idle,outer,factor]

theorem Room.area (a : 0 ≤ δ) (v : Room x h s) : Remap.area x ≤ bill δ x h s :=
  (v.fit.area a).trans (le_mul_of_one_le_left
    ((zero_le_one.trans (v.fit.budget a))) (by simp [Batch.layers]))

theorem paid_result (a : 0 < δ) (x : I → Work F × ℕ) (s : I → ℕ)
    (v : ∀ i, Room (x i).1 (x i).2 (s i)) :
    Paid F x (fun i => (x i).1.result) (fun i => bill δ (x i).1 (x i).2 (s i)) := by
  let T := fun i => bill δ (x i).1 (x i).2 (s i)
  have b : Budget T := fun i => (Remap.budget (fun i => (x i).1) i).trans ((v i).area a.le)
  have p := ((pay_input (fun i => (x i).1)).mono (U:=T) fun i => (v i).area a.le)
  have u := Paid.input (F:=F) (a:=x) (T:=T)
  apply ((u.fst.seq p).pair (u.snd.pair (u.fst.thenFixed fixed_count b))).seq
  exact Contact.paid_distribute a (fun i => request (x i).1 (x i).2) s (fun i => (v i).fit)

end NR15.Flag.Readout
