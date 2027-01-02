import NR15.Tier.PqKey
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

namespace Fast
variable {u : Supply F} {k l t p : ℕ} {a b : Fin n}
  {w x y z : Fin u.1.2.1}

open NR53.Postorder Split.Pages Split.Pages.Compressed
open Phys.Bands
variable {c d : Fin k} {I : Type*} {T : I → ℝ}

namespace Segments
variable {r₀ : Fin (ends u).1}

open Phys.Reader.Collect.Balance
variable {M : Mem (Front.Pile F)} {j : Fin (ends u).1} {i : Fin n}

variable {h : Plan n u} {g : Positive n u} {rack : Rack F}


namespace Compiled
variable (c : Compiled F)
def write (p : ℕ) (B : Recovery.Book F) :=
  let t := c.1.base + p
  store (store B (2*t) (versionAt c t)) (2*t+1) (headerAt c)

def prefixAt := scan (c.1.r.2.2.2) c.write
def emit := c.prefixAt (c.1.last+1-c.1.base)

theorem retain (a : ℕ) (l : a < 2*c.1.base) (p : ℕ) :
    c.prefixAt p a = c.1.r.2.2.2 a := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change c.write p (c.prefixAt p) a = _
    unfold write
    rw [store_other _ _ (by omega),store_other _ _ (by omega),ih]

theorem printed (b : c.1.base ≤ t) (f : t < c.1.base+p) :
    c.prefixAt p (2*t) = versionAt c t ∧ c.prefixAt p (2*t+1) = headerAt c := by
  induction p with
  | zero => omega
  | succ p ih =>
    change c.write p (c.prefixAt p) _ = _ ∧ c.write p (c.prefixAt p) _ = _
    unfold write
    by_cases e : c.1.base+p = t
    · rw [e,store_same,store_other _ _ (by omega),store_same];exact ⟨rfl,rfl⟩
    rw [store_other _ _ (by omega),store_other _ _ (by omega),
      store_other _ _ (by omega),store_other _ _ (by omega)]
    exact ih (by omega)

theorem final (b : c.1.base ≤ t) (f : t ≤ c.1.last) :
    c.emit (2*t) = versionAt c t ∧ c.emit (2*t+1) = headerAt c :=
  c.printed b (by omega)

end Compiled

def finishStage (x : Stage F) := x.frame (compile x).emit
def factory (a : Detailed F) := scan (start a.1.1.1) (fun j r => finishStage (a,j,r))
def finalRack (a : Detailed F) := factory a a.1.2.1.1
def make (x : Opaque F) := finalRack (detail (prepare x))

def Produced (h : Plan n u) (g : Positive n u) (M : Mem (Front.Pile F))
    (t : ℕ) (r : Rack F) :=
  Certified h g t r ∧
    ∀ w : Fin u.1.2.1, w.val < t →
      (∃ C l v, Snapshot (schedule h g) w C l v ∧
        r.2.2.2 (pageAddress w) = Packing.storeSeed
          (Packing.seed n (chief u w.val) (pivot u w.val) C u.2.2.2.2 v l)) ∧
      r.2.2.2 (pageAddress w+1) = Packing.junction F n (picks u M w)

theorem Produced.step (q : Produced h g M (beginAt u j.val) rack)
    (m : Uses n u.1.2 M) (d : ∀ t < u.1.2.1, Shaped n u t) :
    Produced h g M (finish u j.val+1) (finishStage (stage u M j rack)) := by
  let x := stage u M j rack
  let c := compile x
  refine ⟨q.1.advance _,?_⟩
  intro w l
  change (∃ C a v, _ ∧ c.emit (pageAddress w) = _) ∧ c.emit (pageAddress w+1) = _
  have a : c.1.base = beginAt u j.val := at_base j
  have b : c.1.last = finish u j.val := at_last j
  by_cases e : w.val < beginAt u j.val
  · have v := q.2 w e
    rw [Compiled.emit,c.retain _ (by unfold pageAddress;omega),
      c.retain _ (by unfold pageAddress;omega)]
    exact v
  have o : Covers u j w := ⟨le_of_not_gt e,Nat.le_of_lt_succ l⟩
  have r := c.final (t:=w.val) (by omega) (by omega)
  exact ⟨⟨x.images w.val,x.trail w.val,x.vector w.val,q.1.snapshot m (d _ w.isLt) o,
    r.1.trans (q.1.page o)⟩,r.2.trans (header h o)⟩

end Segments
end Fast
end NR53.Recovery.Mid.Fir
