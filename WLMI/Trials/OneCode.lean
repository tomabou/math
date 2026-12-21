import WLMI.Trials.SharedGoals
import WLMI.Uniformity.TwinWide
import WLMI.Language.Direct

/-!
# Uniformity with respect to scalar types

The shape records the fair-bit generator and the entire command, including
index literals, loop bounds and nested timeouts. Only simple types,
instances and proofs are erased.
-/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Uniform
open LV Model
variable {K L Ω : Type} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
    {n r t d a b u v m l : ℕ}

abbrev Bundle (K : Type) [Field K] [DecidableEq K] (r n : ℕ) :=
  Jet K (Input K r n) (Output r n)

def bundle (p : Solver K r n Ω) : Bundle K r n := ⟨_,p.coins,p.code⟩

def unpack (p : Bundle K r n) : Solver K r n p.Space := ⟨p.tape,p.body⟩

mirror_code WLMI.Uniform.bundle

abbrev Shape := Twin.Draw × Twin.Tree

def Implements (shape : Shape) (r n t d : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K],
    ∃ (Ω : Type) (p : Solver K r n Ω), Twin.code p = shape ∧ Twin.WellTyped p ∧
      ∀ x, Checked p x t d

theorem Implements.enlarge {s : Shape} (h : Implements s r n t d) (ht : t ≤ u) (hd : d ≤ v) :
    Implements s r n u v := by
  intro K _ _
  obtain ⟨Ω,p,hc,hw,hp⟩ := h K
  exact ⟨Ω,p,hc,hw,fun x => (hp x).weaken ht hd⟩

theorem realize (p : ∀ o : Twin.World, Bundle o.El r n) (h : coherent% p)
    (hm : ∀ (K : Type) [Field K] [DecidableEq K] (x : Input K r n),
      Checked (unpack (p (Twin.world K))) x t d) :
    Implements (Twin.code (unpack (p (Twin.world ℚ)))) r n t d := by
  intro K _ _
  refine ⟨_,unpack (p (Twin.world K)),?_,h (Twin.world K) (Twin.world K) (Twin.base (@Eq K)),hm K⟩
  have hj := h (Twin.world K) (Twin.world ℚ) (Twin.base fun _ _ => True)
  exact Prod.ext hj.tape.same hj.body.same

theorem wide (Q : MM.Square) (hr : 0 < r) (hn : r ≤ n) (hw : r^6 ≤ n) :
    Implements (Twin.code (Reduce.program ℚ Q hr hn)) r n (budget (Reduce.C Q) 2 n r) (Reduce.D Q*n*r^3) := by
  apply realize (fun o => bundle (Reduce.program o.El Q hr hn)) (by together [])
  intro K _ _ x
  exact Checked.of_run (p:=Reduce.program K Q hr hn) (x:=x)
    (Reduce.meets_wide Q hr hn hw x)

def certain (K : Type) [Field K] [DecidableEq K] (r n : ℕ) : Solver K r n Unit :=
  ⟨.empty,.seq (.atom .fst) (deterministic K r n)⟩

mirror_code WLMI.Uniform.certain

theorem small (hr : 0 < r) (hn : 0 < n) :
    Implements (Twin.code (certain ℚ r n)) r n (96010*n*r^3) (96010*n*r^3) := by
  apply realize (fun o => bundle (certain o.El r n)) (by together [])
  intro K _ _ x
  have hh : 0 < n*r^3 := by positivity
  have hu : ∀ w, ∃ y t, (certain K r n).run x w = (y,t) ∧ Correct x y ∧ t ≤ 96010*n*r^3 := by
    intro w
    obtain ⟨y,t,he,hc,hb⟩ := deterministic_bound hn hr x
    refine ⟨y,3+t,?_,hc,by ring_nf at hb hh ⊢; omega⟩
    simp [certain,Program.run,Cmd.run,he,Source.cost,Atom.ticks,addCost,add_assoc,add_comm]
  have ht := (certain K r n).mean_le (x:=x) (t:=96010*n*r^3) (by
    obtain ⟨y,t,he,_,hh⟩ := hu ()
    simpa [he] using hh)
  exact Checked.of_run (p:=certain K r n) (x:=x) ⟨hu,ht⟩

end WLMI.Uniform
