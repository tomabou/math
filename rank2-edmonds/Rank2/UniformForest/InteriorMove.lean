import Rank2.UniformForest.InteriorStage

set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open OnlineAssets
variable {P : Inner.Kit k}

def desk (k : ℕ) : Stage (Inner.desk k) 256 16 where
  center := EC.snd.pad
  west _ _ := by unfold Inner.desk; dsimp; emit_ec
  east _ j := by cases j <;> unfold Inner.desk <;> dsimp <;> emit_ec

def restore (k : ℕ) : EC (Inner.restore k) 256 16 := by emit_ec

def point (k : ℕ) : EC (Code.seq .fst .snd : Code (Inner.Input k) (Point k)) 256 4 :=
  (EC.fst.seq EC.snd).pad

def blank (k : ℕ) :
    EC (.tab (fun _ => .lit false) : Code (Inner.Moving k) (Point k)) 256 2 := by emit_ec

@[macro_inline] def move (e : Tools P c) (hc : 4096 ≤ c) :
    EC (Inner.move P) c 8320 := by
  have h : 256 ≤ c := by omega
  have E : Stage (Inner.desk k) c 16 :=
    ⟨(desk k).center.mono h le_rfl,fun i j => ((desk k).west i j).mono h le_rfl,
      fun i j => ((desk k).east i j).mono h le_rfl⟩
  have hs := E.slide (Function.Embedding.refl _) ((point k).mono h le_rfl) e (by omega)
  exact ((((blank k).mono h le_rfl).keep hs).seq ((restore k).mono h le_rfl)).pad

end Rank2.UniformForest.Interior
