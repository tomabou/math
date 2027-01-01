import FastLDMI.Parcel.Scatter

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Parcel
open Shear Pulse Batched Redo
noncomputable section
variable {V K W U α : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] [DecidableEq U]
  {C : Finset V} {i : W} {j : V} {A : Matrix V W K} {E : Matrix W V K}
  {a n d k t z m b h β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {G : MM.Kernels} {L : List (Term V W K)} {r : List W}
  {l : List V} {R : Fin m → W} {J : Fin a → V} {Y : Fin k → Term V W K}
  {M : MM.Mat K m a} {q : V → ℤ}

def block (T : MM.Seed) (z : ℕ) (l : List V) (L : List (Term V W K)) (r : List W)
    (A : Matrix V W K) := do
  let R ← vector r
  let J ← vector l
  let Y ← vector L
  let M ← kernel T z R J Y
  scatter R J M A

theorem block_ok (f : Engine T K z d β) (p : r.length ≤ z) (e : l.length ≤ z)
    (c : L.length ≤ d) (u : l.Nodup) (y : r.Nodup) (A : Matrix V W K) (i : W) (j : V) :
    (block T z l L r A).val j i = A j i +
      if j ∈ l then (if i ∈ r then effects L i j else 0) else 0 := by
  simp only [block,bind_val,vector_val]
  exact scatter_ok (kernel_ok f p e c r.get l.get) y u A i j

theorem block_le (f : Engine T K z d β) (p : r.length ≤ z) (e : l.length ≤ z)
    (c : L.length ≤ d) (A : Matrix V W K) :
    (block T z l L r A).time ≤ (300+β)*z^2 := by
  simp only [block,bind_val,vector_val,bind_time,vector_time]
  have g := c.trans f.size
  have h := f.pos.trans_le f.size
  have := kernel_le f p e c r.get l.get L.get
  have := scatter_time r.get l.get (kernel T z r.get l.get L.get).val A
  nlinarith

def rowsOf (T : MM.Seed) (z : ℕ) (l : List V) (L : List (Term V W K))
    (s : List (List W)) (A : Matrix V W K) := roll s ref A (block T z l L)

theorem rowsOf_ok (f : Engine T K z d β) (e : l.length ≤ z) (c : L.length ≤ d) (u : l.Nodup)
    {s : List (List W)} (p : ∀ r ∈ s, r.length ≤ z) (y : s.flatten.Nodup)
    (A : Matrix V W K) (i : W) (j : V) :
    (rowsOf T z l L s A).val j i = A j i +
      if j ∈ l then (if i ∈ s.flatten then effects L i j else 0) else 0 := by
  induction s with
  | nil => simp [rowsOf,roll]
  | cons b s ih =>
    rw [List.flatten_cons] at y
    obtain ⟨h,t,w⟩ := List.nodup_append.mp y
    change (block T z l L b (rowsOf T z l L s A).val).val j i = _
    rw [block_ok f (p b (.head _)) e c u h _ _ _,ih (fun r g => p r (.tail _ g)) t,
      List.flatten_cons]
    by_cases g : i ∈ b
    · have o : i ∉ s.flatten := fun v => w _ g _ v rfl
      simp [g,o]
    simp [g]

def shuttle (T : MM.Seed) (w : Axis W) (z : ℕ) (l : List V) (L : List (Term V W K))
    (A : Matrix V W K) := do
  let u ← chunks z w.indices
  rowsOf T z l L u A

theorem shuttle_ok (f : Engine T K z d β) (e : l.length ≤ z) (c : L.length ≤ d)
    (u : l.Nodup) (w : Axis W) (A : Matrix V W K) (i : W) (j : V) :
    (shuttle T w z l L A).val j i =
      A j i + if j ∈ l then effects L i j else 0 := by
  have y := groups w.indices (f.pos.trans_le f.size)
  rw [shuttle,bind_val,rowsOf_ok f e c u y.bound (by rw [y.flat];exact w.nodup),
    y.flat,if_pos (w.contains i)]

theorem shuttle_le (f : Engine T K z d β) (e : l.length ≤ z) (c : L.length ≤ d)
    (p : z ≤ m) (u : w.len ≤ 3*m) (A : Matrix V W K) :
    (shuttle T w z l L A).time ≤ (1500+4*β)*m*z := by
  have y := f.pos.trans_le f.size
  have g := groups w.indices y
  rw [shuttle,bind_time,rowsOf]
  exact (Nat.add_le_add (Nat.add_le_add_right (chunks_le ..) _)
    (roll_on _ _ _ (fun i k => block_le f (g.bound _ k) e c))).trans
      (rows_bound y p u g.cost)


end
end FastLDMI.Parcel
