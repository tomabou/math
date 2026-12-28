import GMP.Shell.Setup
import GMP.Shell.Family

/-!
# Constant-time access to an entire step from either of its slots

Both materialized slots of a central record identify the same family
and point to the first slot of its zero copy. This is the same name
used by the sibling directory.
-/

namespace GMP.Shell

open Meta Layout

variable {a : Layout.Table} {scan : Array ℕ} {m ℓ h i H j : ℕ}
  {raw : Array Meta} {z : Bundle}

theorem Listed.live {rows : Registry} (p : Listed raw m h rows)
    (hi : i < rows.1.size) (active : (readAt rows.1 i).kind ≠ 0) :
    readAt rows.1 i = readAt raw (i/2) := by
  rw [p.rows] at hi
  unfold readAt at active ⊢
  rw [p.contents _ hi] at active ⊢
  simp only [Option.getD_some,entry] at active ⊢
  by_cases ok : i%2 = 0 ∨ central h (readAt raw (i/2))
  · exact ite_eq_left ok
  rw [ite_eq_right ok] at active
  exact (active rfl).elim

structure SameStep (r q : Meta) : Prop where
  zero : q.kind = 4
  shell : q.shell = r.shell
  step : q.step = r.step
  id : q.zeroId = r.zeroId
  level : q.level = r.level
  side : q.entranceHigh = r.entranceHigh
  entrance : (if q.entranceHigh then q.hi else q.lo) = (if r.entranceHigh then r.hi else r.lo)

theorem sameStep (a : Layout.Table) (m ℓ H j x k : ℕ) :
    SameStep (shellRecord a m ℓ H j x k) (shellRecord a m ℓ H j 0 4) := by
  obtain ⟨hs,hj,hg,hl,hb,he,_⟩ := shell_fields a m ℓ H j x k
  obtain ⟨hs',hj',hg',hl',hb',he',_⟩ := shell_fields a m ℓ H j 0 4
  exact ⟨kind_shell ..,hs'.trans hs.symm,hj'.trans hj.symm,hg'.trans hg.symm,
    hl'.trans hl.symm,hb'.trans hb.symm,he'.trans he.symm⟩

theorem Prepared.at_zero (p : Prepared a scan m ℓ h raw z)
    (fit : Fits a m ℓ) (family : Family a ℓ H j) :
    let g := firstId (Layout.first a m H j)
    0 < g ∧ g%2 = 0 ∧ g+1 < z.1.1.size ∧ readAt z.1.1 g = shellRecord a m ℓ H j 0 4 := by
  have lim : Layout.first a m H j < raw.size := by
    rw [p.physical.size]
    exact first_lt family.2.2.1 (family.reserved fit)
  have nz : 0 < Layout.first a m H j := by unfold Layout.first; have := fit.slots; omega
  refine ⟨by dsimp [firstId]; omega,by simp [firstId],?_,?_⟩
  · rw [p.rows.rows]
    dsimp only [firstId]
    omega
  · rw [readAt,p.rows.first _ lim,Option.getD_some,p.physical.zero_of_family fit family]

theorem Prepared.of_member (p : Prepared a scan m ℓ h raw z)
    (fit : Fits a m ℓ) (family : Family a ℓ H j) (x k : ℕ) :
    let r := shellRecord a m ℓ H j x k
    let g := r.zeroId
    0 < g ∧ g%2 = 0 ∧ g+1 < z.1.1.size ∧ SameStep r (readAt z.1.1 g) := by
  obtain ⟨pos,even,lim,eq⟩ := p.at_zero fit family
  have name := (shell_fields a m ℓ H j x k).2.2.1
  simp only [name,eq]
  exact ⟨pos,even,lim,sameStep ..⟩

theorem Prepared.zero (p : Prepared a scan m ℓ h raw z)
    (fit : Fits a m ℓ) (hi : i < z.1.1.size) (kind : shellKind (readAt z.1.1 i)) :
    let r := readAt z.1.1 i
    let g := r.zeroId
    0 < g ∧ g%2 = 0 ∧ g+1 < z.1.1.size ∧ SameStep r (readAt z.1.1 g) := by
  have live := p.rows.live hi (by unfold shellKind at kind; omega)
  rw [p.rows.rows] at hi
  rw [live] at kind ⊢
  obtain ⟨H,j,family,branches⟩ := p.physical.classify_shell fit (by omega) kind
  rcases branches with ⟨_,_,_,eq⟩|⟨_,eq⟩ <;> rw [eq] <;>
    exact p.of_member fit family _ _

theorem Prepared.direct (p : Prepared a scan m ℓ h raw z)
    (hi : i < z.1.1.size) (kind : (readAt z.1.1 i).kind = 1) :
    (i/2)/2 < m ∧ i/2 = 2*((i/2)/2)+1 := by
  rw [p.rows.live hi (by omega)] at kind
  rw [p.rows.rows] at hi
  exact p.physical.direct_label (by omega) kind

end GMP.Shell
