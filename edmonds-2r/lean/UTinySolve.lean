import UTinyStep

/-!
# Uniform active-transfer solver

The loop uses at most N² shifts and one final round. Neither the
finite support used in the invariant nor any numerical value of the
field is passed to the controller. It uses the supplied grid addresses,
the dimensions and the Boolean answers returned by the tests.
-/
open Fintype RankTwo.Interaction
set_option autoImplicit false
namespace SymbolicRank.Uniform
open ShortProbe Tiny
variable {I F : Type} [DecidableEq I] [Ix I] {q : ℕ}

namespace Job

def tinyLoop (r : Network I) (G : Fin 42 → Slot) (T : Fin q → Slot) :
    ℕ → (I → Slot) → Job (Option (I → Slot))
  | 0, _ => pure none
  | fuel+1, z => do
    match ← tinyStep r G T z with
    | .absent => return none
    | .hit v => return some v
    | .shift v => tinyLoop r G T fuel v

/-- Use the first 42 grid entries for the two short scans and all supplied
entries for line searches. The initial centre is the zero vector. -/
def tiny (N : ℕ) (r : Network I) (G : Fin q → Slot) (h42 : 42 ≤ q) :
    Job (Option (I → Slot)) :=
  tinyLoop r (G ∘ Fin.castLE h42) G (N^2+1) (fun _ => 0)

end Job

namespace Checks
variable [Fintype I] [Field F] [Height F] [DecidableEq F] [Infinite F]
    {N B L k rem : ℕ} {s : Tape F} {r : Network I} {p : Net I F} {A : List I}
    {G : Fin 42 → Slot} {g : Fin 42 → F} {T : Fin q → Slot} {l : Fin q → F}
    {z : I → Slot} {x : I → F}

theorem tinyLoop (hn : card I ≤ N) (qbound : q ≤ 256*(N+1)^3)
    (large : Net.gridLimit I < q) (hp : s.Net r p B) (hg : s.Vec G g L)
    (hl : s.Vec T l L) (ig : Function.Injective g) (il : Function.Injective l)
    (nd : A.Nodup) (all : ∀ i, i ∈ A) (count : k+rem = N^2)
    (hz : s.Vec z x (accumulated k L)) (cz : p.Centre A x rem) :
    Checks s (Job.tinyLoop r G T (rem+1) z) ((rem+1)*stepFee N) (hTiny N B L)
      (fun u ans => match ans with
      | none => ¬ p.N (support A)
      | some v => ∃ y, u.Vec v y (tinyOut N L) ∧ p.ScalarTest y) := by
  induction rem generalizing k s z x with
  | zero =>
    rw [Job.tinyLoop,zero_add,one_mul]
    refine (tinyStep hn qbound large hp hg hl ig il nd all count hz cz).bind'
      (d := 0) (Nat.add_zero _).le le_rfl ?_
    rintro t _ (_|_|_) result
    · exact .done result
    · exact .done result
    · obtain ⟨_,_,bad,_⟩ := result
      exact (Nat.lt_irrefl _ bad).elim
  | succ rem ih =>
    rw [Job.tinyLoop,Nat.succ_mul,add_comm (_*_)]
    refine (tinyStep hn qbound large hp hg hl ig il nd all count hz cz).bind'
      (d := (rem+1)*stepFee N) le_rfl le_rfl ?_
    rintro t st (_|_|v) result
    · exact .done result
    · exact .done result
    · obtain ⟨w,hw,_,cw⟩ := result
      exact ih (k := k+1) (hp.use st) (hg.use st) (hl.use st) (by omega) hw cw

/-- An all-active network either vanishes on all blocks or admits a
regular numerical witness whose height depends only on N and the grid. -/
theorem tiny {G : Fin q → Slot} {g : Fin q → F} (N : ℕ) (hn : card I ≤ N)
    (hq : max 42 (Net.gridLimit I+1) ≤ q) (qbound : q ≤ 256*(N+1)^3)
    (hp : s.Net r p B) (hg : s.Vec G g L) (ig : Function.Injective g) (act : p.Active) :
    Checks s (Job.tiny N r G ((le_max_left _ _).trans hq)) (tinyFee N) (hTiny N B L)
      (fun u ans => match ans with
      | none => ¬ p.N (fun _ => True)
      | some v => ∃ x, u.Vec v x (tinyOut N L) ∧ p.ScalarTest x) := by
  obtain ⟨small,large⟩ := max_le_iff.mp hq
  have grid : s.Vec (G ∘ Fin.castLE small) (subgrid g small) L :=
    fun i => hg (Fin.castLE small i)
  have init : s.Vec (fun _ : I => 0) (0 : I → F) (accumulated 0 L) :=
    fun _ => s.zero.mono (by simp [accumulated])
  have cz := Net.Centre.initial (Ix.nodup_list I) act hn
  have full : support (Ix.list I) = fun _ => True := by
    funext i
    exact propext (iff_true_intro (Ix.mem_list I i))
  refine ((tinyLoop hn qbound large hp grid hg (subgrid_inj ig small) ig
    (Ix.nodup_list I) (Ix.mem_list I) (zero_add _) init cz).mono
    (ShortProbe.total_bound N) le_rfl).map ?_
  rintro _ _ (_|_) result
  · change ¬ p.N (support (Ix.list I)) at result
    rw [full] at result
    exact result
  · exact result

end Checks
end SymbolicRank.Uniform
