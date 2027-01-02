import NR15.Tier.TaWindow
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR15.Solo
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}
variable {d₀ : ℕ} {fire : Prop}
variable {G M : Matrix I I F} {z y : I → F}
variable {A : ArrayIn F} {s : State F} {r₁ : Arc F} {m : Mode F} {n : ℕ}

structure Lane (g : Guide E) (p : I → ℤ) (s : State F) (k : I)
    (r : Arc F) (n : ℕ) : Prop where
  price : r.1 = p k
  speed : g.velocity k = 1 - n
  aims : ∀ a : Arc F, ∀ t : ℤ, ∀ z : I → F, Read s i j a t z →
    probe a.2 r.2 = z ⬝ᵥ g.vec k
  pass : n = 0 → r = left s ∨ r = right s

theorem SoloPair.leftLane (v : SoloPair g color h i j m)
    (u : Merge R σ color p α B c h i j A s) :
    Lane (i:=i) (j:=j) g p s i (left s) (first m) := by
  refine ⟨u.one,v.one.1,?_,fun _ => .inl rfl⟩
  intro a t z b
  rw [b.2.1,v.one.2,dot_axis]

theorem SoloPair.rightLane (v : SoloPair g color h i j m)
    (u : Merge R σ color p α B c h i j A s) :
    Lane (i:=i) (j:=j) g p s j (rolled s m) (last m) := by
  refine ⟨u.two,v.two.1,?_,?_⟩
  · intro a t z b
    change probe _ (tweak _ _ _) = _
    rw [probe_tweak,b.2.1,b.2.2,v.two.2,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,
      smul_eq_mul]
  intro a
  right
  cases v.role <;> simp [rolled,last] at *

theorem Lane.charge {r₂ : Arc F} {r : ℤ} (d : Lane (i:=i) (j:=j) g p s k r₁ n)
    (u : Read s i j r₂ r z) (b : g.velocity k = 1 - n) :
    slack r₂ r₁ (time s) - ↑(n*d₀) =
      r + p k + (d₀:ℤ)*(-1+g.velocity k) := by
  rw [slack,u.1,d.price,b,Nat.cast_mul]
  ring

theorem Lane.positive (d : Lane (i:=i) (j:=j) g p s k r₁ n)
    (x : 0 < n) : g.velocity k ≤ 0 := by have := d.speed;omega

theorem Lane.debit (d : Lane (i:=i) (j:=j) g p s k r₁ n)
    (x : 0 < n) (w : g.point k ≠ h)
    (u : Merge R σ color p α B c h i j A s)
    (q : Handle R color h σ) (r : Scene R B c p α)
    (v : Protected g B c p α d₀ fire)
    (a : Core g color h) (b : g.point h = h) {l : ℕ} (t : l < A.1)
    (j₀ : probe (A.2 l).2 r₁.2 ≠ 0) :
    Holds fire (slack (A.2 l) r₁ (time s) - ↑(n*d₀)) := by
  rcases u.full _ t with y|⟨k₀,m,y⟩|⟨z₁,z₂⟩
  · rw [d.aims _ _ _ y] at j₀
    rw [d.charge y d.speed]
    have z := v.source _ j₀
    rw [or_iff_left (show ¬0 ≤ -1+g.velocity k by have := d.positive x;omega)] at z
    exact z
  · rw [d.aims _ _ _ y] at j₀
    rw [d.charge y d.speed]
    obtain ⟨e,_,g₁⟩ := (q.pinned a r b).arm m.1
    exact q.lower r a b v e (g₁.mpr m.2.2) w (d.positive x) j₀
  have z : Read s i j (A.2 l) ((A.2 l).1-time s) 0 :=
    ⟨by rw [sub_add_cancel],z₁,z₂⟩
  rw [d.aims _ _ _ z,zero_dotProduct] at j₀
  exact (j₀ rfl).elim

end NR15.Petal
