import FastLDMI.Distance.Profile

/-! # Projecting all labels through a tree shortening -/
open Finset LDMI
namespace FastLDMI.Distance
open Numeric Arbor
noncomputable section
variable {T W V I : Type} {B C : Tree T W}
    {x y z : W} {r : ℕ} {d e u : W → ℕ}

def envelope (B : Tree T W) (d : W → ℕ) (x : W) :=
  if h : B.verts.Nonempty then
    B.verts.inf' h (fun i => d i + B.metric i x)
  else 0

theorem envelope_le (d : W → ℕ) (x : W) (h : y ∈ B.verts) :
    envelope B d x ≤ d y + B.metric y x := by
  rw [envelope,dif_pos ⟨y,h⟩]; exact Finset.inf'_le _ h

theorem envelope_eq (d : W → ℕ) (x : W) (h : B.verts.Nonempty) :
    ∃ y ∈ B.verts, envelope B d x = d y + B.metric y x := by
  rw [envelope,dif_pos h]
  exact Finset.exists_mem_eq_inf' _ _

def project (B : Tree T W) (u d : W → ℕ) :=
  envelope (B.shorten u) (fun i => d i - u i)

theorem project_direct (d u : W → ℕ) (h : x ∈ B.verts) :
    project B u d x ≤ d x - u x := by
  simpa [project,Tree.metric_self] using (envelope_le (B := B.shorten u) (fun i => d i - u i) x
    (y := x) h)

theorem project_zero (u : W → ℕ) (h : x ∈ B.verts) (p : d x = 0) :
    project B u d x = 0 := by have := project_direct d u h; omega

theorem project_le (u d : W → ℕ) (x : W) (h : y ∈ B.verts) :
    project B u d x ≤ d y - u y + (B.shorten u).metric y x :=
  envelope_le (B := B.shorten u) _ _ (y := y) h

theorem project_eq (u d : W → ℕ) (x : W) (h : B.verts.Nonempty) :
    ∃ y ∈ B.verts, project B u d x = d y - u y + (B.shorten u).metric y x :=
  envelope_eq (B := B.shorten u) _ _ h

theorem project_mono (u : W → ℕ) (h : ∀ i ∈ B.verts, d i ≤ e i + r) {x : W} (a : x ∈ B.verts) :
    project B u d x ≤ project B u e x + r := by
  obtain ⟨y,k,w⟩ := project_eq u e x (B := B) ⟨x,a⟩
  have := h _ k
  have := project_le u d x k
  omega

theorem contraction (B : Tree T W) (u d e : W → ℕ) :
    dist (B.shorten u) (point _ (project B u d)) (point _ (project B u e)) ≤
      dist B (point B d) (point B e) := by
  have h : ∀ i ∈ B.verts, d i ≤ e i + dist B (point B d) (point B e) ∧
      e i ≤ d i + dist B (point B d) (point B e) :=
    fun i m => dist_le.mp (le_refl (dist B (point B d) (point B e))) ⟨i,m⟩
  refine dist_le.mpr fun j =>
    ⟨project_mono u (fun i m => (h i m).1) j.property,project_mono u (fun i m => (h i m).2) j.property⟩

theorem project_same (u : W → ℕ) (h : point B d = point B e) :
    point (B.shorten u) (project B u d) = point (B.shorten u) (project B u e) := by
  have y := contraction B u d e
  rw [h,dist_self] at y
  exact funext fun i => by have := dist_le.mp y i; omega

variable [DecidableEq W]

theorem Label.projected (h : Label B d) (s : B.Shape) (l : B.Legal u) :
    Label (B.shorten u) (project B u d) := by
  constructor
  · intro i _ j _
    obtain ⟨k,t,e⟩ := project_eq u d j s.nonempty
    have := project_le u d i t
    have := (B.shorten u).metric_triangle k j i
    omega
  intro i _ j _
  obtain ⟨k,t,e⟩ := project_eq u d i s.nonempty
  obtain ⟨m,a,b⟩ := project_eq u d j s.nonempty
  have w : (B.shorten u).metric k m ≤ d k - u k + (d m - u m) := by
    by_cases v : k = m
    · simp [v,Tree.metric_self]
    obtain ⟨_,eq⟩ := s.path l t a v
    have := h.lower t a
    omega
  have p := (B.shorten u).metric_triangle i k j
  have q := (B.shorten u).metric_triangle k m j
  rw [comm _ i k] at p
  omega

def shift (B : Tree T W) (u : W → ℕ) (D : MatrixD V W) : MatrixD V W :=
  fun i => project B u (D i)

theorem Grid.projected {t : Finset T} {D : MatrixD (Axes T I) W}
    (a : Grid B t D) (s : B.Shape) (l : B.Legal u) :
    Grid (B.shorten u) t (shift B u D) :=
  ⟨fun i => (a.label i).projected s l,fun i h => project_zero u (s.placed i) (a.live _ h)⟩

end
end FastLDMI.Distance
