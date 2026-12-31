import NR53.RapidGate
import NR53.SeekPaid
import NR53.RapidJump

/-! Compile each test to scalar reads, arithmetic and a charged disjunction over the axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Rapid
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
variable {w : Layer F} {l q m : ℕ}

def charge (z : Layer F) := effort z * (z.1.1.1 + 1)

/-! Visit whole runs in postorder. A deterministic program performs the search, jumps, writes, and recursive calls. -/
def setup (z : Layer F) (w : Replace.Packet F) : State F :=
  ((jump z (width z),tail z),merged z (width z),false,w)

def enter (x : Input F × ℕ) :=
  (if pending x.1.1 then 2 else 0,setup x.1.1 x.1.2)

def pipe : FanFold (Input F) (Replace.Packet F) (State F) :=
  ⟨Prod.snd,enter,ask,put,fun w => w.2.2.2,fun x => charge x.1.1,fun _ => 1⟩

def walk (e : ℕ) (z : Layer F) (b : Replace.Packet F) := pipe.visit e (z,b)
def push (z : Layer F) (b : Replace.Packet F) := addLine b (merged z (width z))

theorem done (w : pending z = false) :
    walk (e+1) z b₀ = (b₀,charge z+2) := by
  simp [walk,pipe,FanFold.visit,enter,w,FanFold.follow,setup]
  omega

theorem step (w : pending z = true) :
    walk (e+1) z b₀ =
      let y := walk e (jump z (width z)) b₀
      let x := walk e (tail z) (push z y.1)
      (x.1,y.2+x.2+charge z+4) := by
  simp only [walk,pipe,FanFold.visit,enter,w,ite_true,FanFold.follow,
    ask,setup,put,Bool.false_eq_true,ite_false,push,Nat.add_zero]
  congr 1
  omega

def result (z : Layer F) := walk (Roll.depth z+1) z (start z)
def extract (z : Layer F) := (result z).1

end NR53.Phys.Reader.Collect.Rapid
