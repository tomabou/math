import FastLDMI.Batched.Commit

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Batched
open Shear Pulse
noncomputable section
variable {V K W α β : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D : Finset V} {i : W} {j : V} {x y : Matrix W V K} {q : Matrix V W K}
  {l : List α} {a n d k t m b : ℕ} {v : Axis V} {w : Axis W}
  {g : Rack.Guide V} {T : MM.Seed} {L : List (Term V W K)} {r : List W}
open Redo
variable {R : Fin m → W} {Y : Fin k → Term V W K}
variable {M : MM.Mat K m g.len}

def group (T : MM.Seed) (g : Rack.Guide V) (L : List (Term V W K)) (r : List W)
    (x : Matrix W V K) := do
  let R ← vector r
  let Y ← vector L
  let M ← multiply T g R Y
  commit g R M x

theorem group_val (a : Rack.Lists g C) (h : Kernel T K C.card d b)
    (p : r.length ≤ C.card) (e : L.length ≤ d) (z : r.Nodup)
    (x : Matrix W V K) (i : W) (k : j ∈ C) :
    (group T g L r x).val i j = x i j + (if i ∈ r then effects L i j else 0) := by
  rw [← a.length] at h p
  simp only [group,bind_val,vector_val]
  exact commit_rows a (block_val h p e r.get) z x i k

theorem group_le (a : Rack.Lists g C) (h : Kernel T K C.card d b)
    (p : r.length ≤ C.card) (e : L.length ≤ d) (x : Matrix W V K) :
    (group T g L r x).time ≤ (300+b)*C.card^2 := by
  simp only [group,bind_time,bind_val,vector_val,vector_time]
  have t := commit_le a r.get (multiply T g r.get L.get).val x
  have y := h.dim.trans_le h.small
  have k := e.trans h.small
  rw [← a.length] at h p
  have z := block_le h p e r.get L.get
  rw [a.length] at p
  have z' := z.trans (show (80+b)*g.len^2 ≤ (80+b)*C.card^2 by rw [a.length])
  nlinarith

def rows (T : MM.Seed) (g : Rack.Guide V) (L : List (Term V W K))
    (u : List (List W)) (x : Matrix W V K) :=
  roll u ref x (group T g L)

theorem rows_val (a : Rack.Lists g C) (h : Kernel T K C.card d b)
    (e : L.length ≤ d) {u : List (List W)} (p : ∀ r ∈ u, r.length ≤ C.card)
    (z : u.flatten.Nodup) (x : Matrix W V K) (i : W) (k : j ∈ C) :
    (rows T g L u x).val i j =
      x i j + (if i ∈ u.flatten then effects L i j else 0) := by
  induction u with
  | nil => simp [rows,roll]
  | cons r u ih =>
    rw [List.flatten_cons] at z
    obtain ⟨l,t,w⟩ := List.nodup_append.mp z
    change (group T g L r (rows T g L u x).val).val i j = _
    rw [group_val a h (p r (.head _)) e l _ _ k,ih (fun r g => p r (.tail _ g)) t,
      List.flatten_cons]
    simp only [List.mem_append]
    by_cases g : i ∈ r
    · have y : i ∉ u.flatten := fun h => w _ g _ h rfl
      simp [g,y]
    simp [g]


end
end FastLDMI.Batched
