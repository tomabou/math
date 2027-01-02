import NR15.Tier.ThChoice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}
open NR53.Repair
variable {K : Matrix (Fin n) (Fin n) F} {σ : Option (Fin n × Fin n)}
  {f : Fin n → F}
local notation "px" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "py" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst (hopBack x)))))
local notation "rx" => startHubs R (Prod.fst (Prod.fst x))
local notation "ry" => w.peel.hubs
local notation "M" => TickMatrix w
local notation "d" => elapsed x

local notation "sy" => startHubs ry (Prod.fst (Prod.fst (hopBack x)))
local notation "az" => Prod.fst (Prod.snd (Prod.fst (Prod.fst x)))

variable {t l : ℕ} {u : Moment F} {A : ArrayIn F}

variable {k' : Fin n} {target : Prop}

variable {hand : Bool} {o : State F} {b : ℕ} {a : Arc F}
  {α β : ℤ} {γ : F} {y : Forecast F}

variable {z : Agenda F} {e : ℕ}
local notation "z₀" => report σ hand A o b a β γ

variable {cards : Fin n → Agenda F}

variable {cap goal : ℕ}
variable {N : Matrix (Fin n) (Fin n) F} {origin : Cabinet F}
  {pairs : Fin n → Fin n × Fin n}
local notation "pp" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst origin))))


def currentState (z : Agenda F) (t : ℕ) := partialState (client (diary z) t) t
def peak (z : Agenda F) := (diary z 5).1

def ray (i j : Fin n) (r : Ray F) : Fin n → F :=
  r.1 • Skew.axis F i + r.2 • Skew.axis F j

theorem move_row (A N : Matrix (Fin n) (Fin n) F) (k : Fin n)
    (e : A k = Skew.axis F k) : (A*N) k = N k := by
  ext i
  change A k ⬝ᵥ _ = _
  rw [e,axis_dot]

theorem shear_row (A N : Matrix (Fin n) (Fin n) F) (k h : Fin n) {q : F}
    (e : A k = Skew.axis F k - q • Skew.axis F h) :
    (A*N) k = N k - q • N h := by
  ext i
  change A k ⬝ᵥ _ = _
  rw [e,sub_dotProduct,axis_dot,smul_dotProduct,axis_dot]
  rfl

theorem ray_apply (i j : Fin n) (r : Ray F) (f : Fin n → F) :
    ray i j r ⬝ᵥ f = probe (f i,f j) r := by
  rw [ray,add_dotProduct,smul_dotProduct,smul_dotProduct,axis_dot,axis_dot]
  simp only [probe,smul_eq_mul,mul_comm]

theorem ray_step (i j : Fin n) :
    ray i j (right (step s m e)).2 =
    ray i j (right s).2 - axle s m e • ray i j (left s).2 := by
  apply dual_eq
  intro y
  rw [dotProduct_comm,dotProduct_comm y,sub_dotProduct,smul_dotProduct,smul_eq_mul,
    ray_apply,ray_apply,ray_apply]
  exact light (0,y i,y j)

theorem both_rays (l : Link i j K p q s m e)
    (r₁ : N i = ray i j (left s).2) (r₂ : N j = ray i j (right s).2) :
    (K*N) i = ray i j (left (step s m e)).2 ∧
    (K*N) j = ray i j (right (step s m e)).2 := by
  rw [move_row _ _ _ l.firstAxis,shear_row _ _ _ _ l.lastAxis,r₁,r₂,ray_step]
  exact ⟨rfl,rfl⟩

theorem Pairing.current (v : Pairing R x color h K σ k b t z i j A s) :
    currentState z t = s := by
  obtain ⟨_,r,f⟩ := v.book
  rw [currentState,f,← v.time_eq,r.list,r.read.1]

theorem Pairing.peak (v : Pairing R x color h K σ k b t z i j A s)
    (e : enters z t) : Chamber.peak z = s := by
  obtain ⟨_,r,f⟩ := v.book
  rw [Chamber.peak,f,filed (by decide : 5 < 6),r.joined (v.join.mp e)]

theorem Pairing.whereAt (v : Pairing R x color h K σ k b t z i j A s) :
    k = chooseAx (front z) i j := by
  obtain ⟨_,_,_,c,_,_,rfl⟩ := v.seen
  exact c

theorem Pairing.price (v : Pairing R x color h K σ k b t z i j A s) :
    px k = (branch (front z) s).1 := by
  rw [v.whereAt]
  cases front z
  · exact v.data.join.two.symm
  exact v.data.join.one.symm

end NR15.Chamber
