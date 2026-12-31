import Rank2.Meso.Packet

/-! The trial factors have a height bound in terms of the dense tables alone. This allows their repeated insertion into a single register. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

variable {T : Mid s K} {q : Code (Input m n p s) (Output m n s)}

omit [DecidableEq K] in
theorem applied (hr : Resolves (Bundle.subB σ C) (scales ((y-x) ∘ σ)) T)
    (he : Palette.insert σ T = S) (L : Matrix (Fin n) (Line m) K) (R : EntryTable m p K) :
    Applied L C R S σ x y (factors L C R σ T) := by
  subst S
  exact ⟨⟨T,hr,rfl⟩,(Palette.inserted_product _ _ L C).symm,
    (Palette.inserted_product _ _ C C).symm,(Palette.inserted_product _ _ C R).symm⟩

def moveH (P : ℕ[X]) (m h : ℕ) := h+h+3 + P.eval (h+h+3+m)

def input (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
    (σ : Fin s ↪ Fin m) (x y : Fin m → K) : Input m n p s K :=
  let e := Bundle.atLine σ
  (((y-x) ∘ σ),L.submatrix id e,C.submatrix id e,R.submatrix e id)

theorem inner (hq : Shifts σ q w P) (hd : Dense g h L C R)
    (hx : Stage.Bounded g h x) (hy : Stage.Bounded g h y)
    (hr : Resolves (Bundle.subB σ C) (scales ((y-x) ∘ σ)) T) :
    let e := Bundle.atLine σ
    ∃ f, (f = true ↔ L.submatrix id e * T * R.submatrix e id ≠ 0) ∧
      Meets (q.run (height g) (input L C R σ x y))
        (f,L.submatrix id e * T,C.submatrix id e * T) w (moveH P m h) ∧
      Low g (moveH P m h) (Change m n p s) (factors L C R σ T) := by
  let e := Bundle.atLine σ
  have h₀ : h ≤ h+h+3 := by omega
  have hb : Stage.Bounded g (h+h+3) ((y-x) ∘ σ) :=
    fun i => height_sub (hy (σ i)) (hx (σ i))
  obtain ⟨f,hf,hm,hl,hc⟩ := hq K g _ _ (L.submatrix id e) (C.submatrix id e) (R.submatrix e id) T
    hb (fun i j => (hd.left i (e j)).trans h₀) (fun i j => (hd.core i (e j)).trans h₀)
    (fun i j => (hd.right (e i) j).trans h₀) hr
  have h₁ : h ≤ moveH P m h := h₀.trans (Nat.le_add_right ..)
  have h₂ : P.eval (h+h+3+m) ≤ moveH P m h := Nat.le_add_left ..
  exact ⟨f,hf,hm.weaken le_rfl h₂,hl.mono h₂,hc.mono h₂,
    fun i j => (hd.core (e i) j).trans h₁,fun i j => (hd.right (e i) j).trans h₁⟩

def moving (σ : Fin s ↪ Fin m) (f : Fetch m n p a s) (q : Code (Input m n p s) (Output m n s)) :
    Code (Trial m n p a) (Both Flag (Change m n p s)) :=
  Code.keep (.seq .fst f) (Code.keep ((prep σ n p a).seq q) (finish m n p a s))

theorem moving_ok {f : Fetch m n p a s} (hf : Gets σ f t H) (hq : Shifts σ q w P)
    (ha : Base g h A L C R) (hd : Dense g h L C R)
    (hx : Stage.Bounded g h x) (hy : Stage.Bounded g h y)
    (hr : Resolves (Bundle.subB σ C) (scales ((y-x) ∘ σ)) T)
    (he : Palette.insert σ T = S) :
    ∃ b, (b = true ↔ L*S*R ≠ 0) ∧
      Meets ((moving σ f q).run (height g) (A,x,y)) (b,factors L C R σ T)
        (t+s*7+w) (striped m H h + moveH P m h) := by
  subst S
  have hi : Meets ((.fst : Code (Trial m n p a) _).run (height g) (A,x,y)) A 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hm := seq_meets hi (hf K g h A L C R ha)
  have hp := prep_ok σ A (packet L C R σ) hx hy
  obtain ⟨b,hb,hq',_⟩ := inner hq hd hx hy hr
  have hv := keep_meets (seq_meets hp hq') (finish_ok g A x y L C R σ T b)
  rw [Palette.inserted_product]
  have hh : h+h+3 ≤ moveH P m h := Nat.le_add_right ..
  exact ⟨b,hb,(keep_meets hm hv).weaken (by omega) (by omega)⟩

end Delay
end Rank2.Meso
