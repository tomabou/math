import FastLDMI.TS2.Select.Names

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Select

open Oracle Recursive
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {K : Type} [Field K] [DecidableEq K] {m n k c l N C : ℕ}
    {w : Fin m → ℕ} {Q : Fin n → Finset (Labels m)}
    {s : Slots (Fin m)} {B : Matrix (Fin m) (Fin m) K} {f y : Fin m → K}
    {X : Matrix (Fin n) (Fin m) K} {P : Front.Picks (Fin n) K m}
    {D : Finset (Fin m)} {R : Finset (Fin n)}
    {o : Axis (Fin n)} {a : Axis (Fin m)}
    {i : Fin n} {j : Fin P.length} {u b : Fin m}

variable {L : List (Fin m)} {Y : List (Fin n)} {l₀ : Fin m → Fin n}

def keep (u : Fin m) (l₀ : Fin m → Fin n) (Q : Fin n → Finset (Labels m))
    (X : Matrix (Fin n) (Fin m) K) : Record (Fin m) K where
  indices := univ.erase u
  height := 0
  vector := X.submatrix l₀ id
  pick i := extract (Q (l₀ i))

theorem Covers.here (g : Covers D P l₀) (x : b ∈ D) : ∃ j, Front.code P j = l₀ b := by
  have y : l₀ b ∈ D.image l₀ := mem_image_of_mem _ x
  rw [g,←Front.code_range] at y
  simpa using y

theorem Covers.find (g : Covers D P l₀) (j : Fin P.length) :
    ∃ b ∈ D, l₀ b = Front.code P j := by
  apply mem_image.mp
  rw [g,←Front.code_range]
  exact mem_image_of_mem _ (mem_univ j)

theorem Picked.keep (t : Picked s B f w N Q X P) (g : Covers (univ.erase u) P l₀) :
    Compress.Optimal s w B f univ u (Select.keep u l₀ Q X) := by
  refine ⟨mem_univ _,rfl,fun _ _ => subset_univ _,?_,?_,?_⟩
  · intro i x
    obtain ⟨j,a⟩ := g.here x
    change Port.Distinct _ (extract (Q (l₀ i)))
    rw [←a]
    exact t.legal j
  · intro i _ y
    exact t.signal _ _
  intro D _ y z
  obtain ⟨j,n,c⟩ := t.covers z
  obtain ⟨i,m,a⟩ := g.find j
  refine ⟨i,m,?_⟩
  change y ⬝ᵥ X (l₀ i) ≠ 0 ∧ _ ≤ Compress.score w (extract (Q (l₀ i)))
  rw [a]
  exact ⟨n,c⟩

def take (a : Axis (Fin m)) (l₀ : Fin m → Fin n) (Q : Fin n → Finset (Labels m)) :=
  tab a fun i => do
    let j ← read l₀ i
    let b ← read Q j
    Pulse.mask a fun k => Pulse.bit b (inr k)

theorem take_val (a : Axis (Fin m)) (l₀ : Fin m → Fin n) (Q : Fin n → Finset (Labels m)) :
    (take a l₀ Q).val = fun i => extract (Q (l₀ i)) := by
  ext i j; simp [take,tab_val,Pulse.mask_val,Pulse.bit,Pulse.read,Oracle.extract]

theorem take_time (a : Axis (Fin m)) (l₀ : Fin m → Fin n) (Q : Fin n → Finset (Labels m)) :
    (take a l₀ Q).time ≤ 4+m*(16+m*7) := by
  refine (tab_le a (n:=12+a.len*7) ?_).trans ?_
  · intro i
    simp only [bind_time,Pulse.read]
    have h := Pulse.mask_le a (n:=3) (p:=fun k => Pulse.bit (Q (l₀ i)) (inr k))
      (fun _ => le_rfl)
    omega
  rw [Axis.length_eq,Fintype.card_fin]
  linarith

end Select

end
end FastLDMI.TS2
