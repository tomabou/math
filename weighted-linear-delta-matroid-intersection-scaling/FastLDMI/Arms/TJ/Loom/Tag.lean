import FastLDMI.Arms.TJ.Loom.Allow

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

variable {pos : Fin b → Fin n} {ρ : Fin n → K}

theorem cap (a : Part h B s D m c X.site G o) (p : Positions l X pos) :
    (allow d s D m X.cap.val l (⟨X.site.zone,o⟩::N)).result = false ↔
      X.site.pivot ∈ erased D m s := by simp [allow,p.cap,a.pivot]

theorem via (a : Part h B s D m c X.site G o) (p : Positions l X pos) (i : Fin b) :
    (allow d s D m (pos i).val l (⟨X.site.zone,o⟩::N)).result =
      (live d s D m X.site.zone o i.val).result := by
  have t := (p.via _).mp ((p.hit _).mpr ⟨i,rfl⟩)
  simp only [allow,a.good.size,if_pos (show (pos i).val < l+(b+1) by omega),
    if_neg t.1.ne',show l+b-(pos i).val=i.val by rw [p.atSlot];omega]

theorem tail (a : Part h B s D m c X.site G o) (p : l+(b+1) ≤ k) :
    (allow d s D m k l (⟨X.site.zone,o⟩::N)).result =
      (allow d s D m k (l+(b+1)) N).result := by
  simp only [allow,a.good.size,if_neg p.not_gt]

def Marked (d : Axis V) (s D : Finset V) (m : V → V) (l : ℕ)
    (N : List (Block V K)) (ρ : Fin n → K) :=
  ∀ i : Fin n, l ≤ i.val → (allow d s D m i.val l N).result = false → ρ i = 0

theorem marked_iff (a : Part h B s D m c X.site G o) (p : Positions l X pos) :
    Marked d s D m l (⟨X.site.zone,o⟩::N) ρ ↔
      (X.site.pivot ∈ erased D m s → ρ X.cap = 0) ∧
      (∀ i : Fin b, (live d s D m X.site.zone o i.val).result = false → ρ (pos i) = 0) ∧
      Marked d s D m (l+(b+1)) N ρ := by
  constructor
  · exact fun h => ⟨fun e => h X.cap p.cap.ge ((cap a p).mpr e),
      fun i t => h _ ((p.via _).mp ((p.hit _).mpr ⟨i,rfl⟩)).1.le ((via a p i).trans t),
      fun i l e => h _ (by omega) ((tail a l).trans e)⟩
  rintro ⟨u,v,w⟩ i k t
  by_cases e : l+(b+1) ≤ i.val
  · exact w _ e ((tail a e).symm.trans t)
  have z := (p.full i).mpr ⟨k,lt_of_not_ge e⟩
  rcases mem_insert.mp z with rfl|y
  · exact u ((cap a p).mp t)
  obtain ⟨i,rfl⟩ := (p.hit _).mp y
  exact v i ((via a p i).symm.trans t)

theorem marked_zero :
    Marked d s D m 0 N ρ ↔ Cull.Allowed (openSet d s D m N n).result ρ := by
  simp [Marked,Cull.Allowed,openSet]

end Loom

end
end FastLDMI.Arms.TJ
