import FastLDMI.Global.Clay.Contact

/-! # Allocation of the archive addresses on a fixed shelf -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Clay
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : Finset V} {N H R γ β : ℕ} {h i j : V} {e : U → V} {g : W → V} {k b c : U} {r : W}
    {φ : V → K}  {u : Record U K} {w : Record W K}
    {a : Axis U} {v : Axis V} {s : Slots U} {X Y : Info V K} {y z : V → K}
    {t : U → K}
    {l : List V} {C' : Finset V} {f : V → ℕ} {m : V → V} {o : V → Engine V K}
    {J F : Matrix U U K} {l₀ : ℤ} {n : ℕ}

    {Z : V → Spoke.Cell V K} {ind : V → U} {op : Heavy.Machine U K}
    {D₀ : Finset U}
    {ι : V → W} {d : List U} {D' : List (W → K)} {i' j' p : U} {F' : Matrix W V K}

/-- The caller provides distinct addresses reserved for this one
branch. Repeated keys can consume extra addresses but never alias. -/
def take (x : U → W) : List U → List W → Pulse (U → W)
  | [],_ => do
    let _ ← ref false
    ref x
  | _::_,[] => do
    let _ ← ref true
    let _ ← ref false
    ref x
  | i::l,j::r => do
    let _ ← ref true
    let _ ← ref true
    let i ← ref i
    let _ ← ref l
    let j ← ref j
    let _ ← ref r
    let y ← take x l r
    Pulse.put y i j

theorem take_time (x : U → W) (d : List U) (r : List W) :
    (take x d r).time ≤ 5+d.length*17 := by
  induction d generalizing r with
  | nil => simp only [take,bind_time,ref_time];omega
  | cons i d ih =>
    cases r with
    | nil => simp only [take,bind_time,ref_time];omega
    | cons j r =>
      simp only [take,bind_time,ref_time,ref_val,Pulse.put,List.length_cons,Nat.succ_mul]
      have := ih r
      omega

theorem take_ok (x : U → W) {r : List W} (u : r.Nodup) (v : d.length ≤ r.length) :
    (∀ i ∈ d, (take x d r).val i ∈ r) ∧
      ∀ i ∈ d, ∀ j ∈ d, (take x d r).val i = (take x d r).val j → i = j := by
  induction d generalizing r with
  | nil => simp
  | cons i d ih =>
    cases r with
    | nil => simp at v
    | cons j r =>
      obtain ⟨n,w⟩ := List.nodup_cons.mp u
      obtain ⟨m,p⟩ := ih w (by simpa using v)
      simp only [take,bind_val,ref_val,Pulse.put,List.mem_cons]
      constructor
      · rintro t (rfl|t')
        · exact Or.inl (Function.update_self ..)
        by_cases y : t=i
        · subst t; exact Or.inl (Function.update_self ..)
        exact Or.inr (by rw [Function.update_of_ne y];exact m t t')
      intro t e b f z
      by_cases t' : t=i
      · subst t
        by_contra b'
        rw [Function.update_self,Function.update_of_ne (Ne.symm b')] at z
        exact n (z.symm ▸ m b (f.resolve_left (Ne.symm b')))
      by_cases b' : b=i
      · subst b
        rw [Function.update_self,Function.update_of_ne t'] at z
        exact (n (z ▸ m t (e.resolve_left t'))).elim
      rw [Function.update_of_ne t',Function.update_of_ne b'] at z
      exact p _ (e.resolve_left t') _ (f.resolve_left b') z

def allocate (ρ : U → W) (τ : W → U) (r : List W) (op : Heavy.Machine U K) := do
  let d ← ref op.special
  let u ← take ρ d r
  let f ← ref ρ
  let g ← ref τ
  ref (Press.Layout.mk f g u)

structure Pool (ι : V → W) (r : List W) (n : ℕ) : Prop where
  free : r.Nodup
  room : n ≤ r.length
  off : ∀ i ∈ r, ∀ j, i ≠ ι j

structure Granted (ρ : U → W) (τ : W → U) (r : List W) (op : Heavy.Machine U K)
    (D : Press.Layout U W) : Prop extends Press.Placed D op where
  live : D.live = ρ
  back : D.localAt = τ
  owned : ∀ i ∈ op.special, D.archive i ∈ r

theorem allocate_ok (ρ : U → W) (τ : W → U) {r : List W} (r₁ : Pool ι r n)
    (r₂ : op.special.length ≤ n) (r₃ : Function.LeftInverse τ ρ)
    (r₄ : ρ = ι ∘ e) :
    (allocate ρ τ r op).Ensures (Granted ρ τ r op) (14+n*17) := by
  obtain ⟨m,p⟩ := take_ok ρ r₁.free (r₂.trans r₁.room)
  constructor
  · refine ⟨⟨r₃,?_,p⟩,rfl,rfl,m⟩
    intro i t j
    exact r₄.symm ▸ r₁.off _ (m i t) (e j)
  simp only [allocate,bind_time,ref_time,ref_val]
  have := take_time ρ op.special r;omega

end
end FastLDMI.Global.Clay
