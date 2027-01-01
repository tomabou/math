import UElimOps

/-! # Initialization, pivot scans and outer products -/

set_option autoImplicit false
namespace SymbolicRank.Uniform.Pivoting

variable {J K F : Type} [Field F] [Height F] [DecidableEq F]
    {s : Tape F} {r b B H N : ℕ}

theorem prepend_checked (s : Tape F) (i : J) (f : Fin r → J)
    (h : r+1 ≤ N) (H : ℕ) :
    Checks s (prepend i f) (block N) H (fun _ g => g = Fin.cons i f) := by
  have cost : Fintype.card (Fin (r+1)) * (0+12) + 2 ≤ block N := by
    rw [Fintype.card_fin]
    exact index_cost h
  unfold prepend
  refine ((Checks.tab (s := s) (c := 0) (H := H)
    (P := fun a _ x => x = (Fin.cons i f : Fin (r+1) → J) a)
    (fun _ _ _ _ _ h => h) ?_).mono cost le_rfl).map ?_
  · exact fun _ _ _ => Checks.done rfl
  · exact fun _ _ _ e => funext e

variable [Ix J] [Ix K] [Fintype J] [Fintype K]
    {A : Matrix J K Slot} {M : Matrix J K F}

theorem update_checked (pos : Bool)
    {p : Slot} {x : J → Slot} {y : K → Slot} {d : F} {u : J → F} {v : K → F}
    (a : s.Mat A M b) (hp : s.Val p d b) (hx : s.Vec x u b) (hy : s.Vec y v b)
    (nz : d ≠ 0) (size : 4 * b + 4 ≤ H)
    (hJ : Fintype.card J ≤ N) (hK : Fintype.card K ≤ N) :
    Checks s (update pos A p x y) (block N) H
      (fun t R => t.Mat R (Elim.bump pos M d u v) H) := by
  unfold update
  refine (Checks.mat (c := 24) ?_).mono (dense_cost hJ hK le_rfl) le_rfl
  intro i j t st
  refine (cell_checked pos ((a i j).use st) (hp.use st)
    ((hx i).use st) ((hy j).use st) nz size).map ?_
  exact fun _ _ _ out => out.congr (Elim.bump_apply ..).symm

theorem probe_checked (a : s.Mat A M b) (hJ : Fintype.card J ≤ N)
    (hK : Fintype.card K ≤ N) (H : ℕ) :
    Checks s (probe A) (block N) H (fun _ out => match out with
      | none => M = 0
      | some e => M e.1 e.2 ≠ 0) := by
  unfold probe
  refine ((Checks.scan (s := s) (H := H) (c := 4)
    (P := fun _ (e : J × K) => M e.1 e.2 ≠ 0)
    (fail := fun e : J × K => M e.1 e.2 = 0) ?_).mono (scan_cost hJ hK) le_rfl).map ?_
  · intro e t st
    refine (Checks.nz ((a e.1 e.2).use st) H).bind' (d := 0) le_rfl le_rfl ?_
    intro u _ nz test
    refine Checks.done ?_
    cases nz
    · simpa using test
    · exact test.mp rfl
  · intro t _ z out
    cases z with
    | none => exact Matrix.ext (fun i j => out (i,j))
    | some e => exact out

theorem zeros_checked (s : Tape F) (hJ : Fintype.card J ≤ N)
    (hK : Fintype.card K ≤ N) (H : ℕ) :
    Checks s (zeros J K) (block N) H (fun t A => t.Mat A 0 1) := by
  unfold zeros
  refine (Checks.mat (c := 0) ?_).mono (dense_cost hJ hK (by decide)) le_rfl
  exact fun _ _ t _ => Checks.done t.zero

variable [DecidableEq J] [DecidableEq K]

theorem eye_checked (s : Tape F) (hJ : Fintype.card J ≤ N) (H : ℕ) :
    Checks s (eye J) (block N) H (fun t A => t.Mat A 1 1) := by
  unfold eye
  refine (Checks.mat (c := 0) ?_).mono (dense_cost hJ hJ (by decide)) le_rfl
  intro i j t _
  refine Checks.done ?_
  by_cases h : i = j
  · simpa only [Matrix.one_apply,if_pos h] using t.one
  · simpa only [Matrix.one_apply,if_neg h] using t.zero

theorem start_checked (a : s.Mat A M B) (hJ : Fintype.card J ≤ N)
    (hK : Fintype.card K ≤ N) :
    Checks s (start A) (3 * block N) (hElim N B)
      (fun t w => Good t w M 0 (Elim.stageHt N B) ∧ w.result.r = 0) := by
  unfold start
  have bound := Elim.stage_min N B
  have one : 1 ≤ Elim.stageHt N B := by omega
  refine (zeros_checked s hK hJ (hElim N B)).bind' (d := 2 * block N) (by omega) le_rfl ?_
  intro t st G mg
  refine (eye_checked t hJ (hElim N B)).bind' (d := block N) (by omega) le_rfl ?_
  intro u tu L ml
  refine (eye_checked u hK (hElim N B)).bind' (d := 0) le_rfl le_rfl ?_
  intro v uv R mr
  have tv := tu.trans uv
  refine Checks.done ⟨⟨Elim.initial M,(mg.use tv).mono one,?_,?_,?_⟩,rfl⟩
  · exact ((ml.use uv).mono one).congr (by simp [Elim.left])
  · exact (mr.mono one).congr (by simp [Elim.right])
  · exact ((a.use (st.trans tv)).mono (by omega)).congr (by simp [Elim.residual])

end SymbolicRank.Uniform.Pivoting
