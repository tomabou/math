import Rank2.UniformElim.Speed

/-! Direct finite-vector interface. The result includes the rank,
the embedded selected inverse, and both construction and execution costs. -/
set_option autoImplicit false
namespace Rank2.UniformElim
open UniformMM

variable {K : Type} [Field K] [DecidableEq K] {h w n b C : ℕ} {D s : ℝ} {B : Config}

def run (B : Config) (n : ℕ) (f : K → ℕ) (M : Array2 K h w) :
    Run (ℕ × Array2 K w h) :=
  let p := build B n h w
  let r := p.tape.exec f M
  ⟨r.val,p.work+r.work,r.peak⟩

def solve (B : Config) (n : ℕ) (M : Array2 K h w) : ℕ × Array2 K w h :=
  (run B n (fun _ => 0) M).val

theorem run_same (B : Config) (n : ℕ) (M : Array2 K h w) (f g : K → ℕ) :
    (run B n f M).val = (run B n g M).val ∧
    (run B n f M).work = (run B n g M).work := by
  let p := build B n h w
  obtain ⟨a,b,_⟩ := Tape.agrees f p.tape M
  obtain ⟨u,v,_⟩ := Tape.agrees g p.tape M
  obtain ⟨ha,hb⟩ := Code.run_same p.code f g (graph M)
  refine ⟨?_,congrArg (p.work + ·) (b.trans (hb.trans v.symm))⟩
  have he : ((run B n f M).val.1, graph (run B n f M).val.2) =
      ((run B n g M).val.1, graph (run B n g M).val.2) :=
    a.trans (ha.trans u.symm)
  refine Prod.ext (congrArg (fun x : ℕ × Matrix (Fin w) (Fin h) K => x.1) he) ?_
  ext i hi j hj
  exact congrArg (fun y : ℕ × Matrix (Fin w) (Fin h) K => y.2 ⟨i,hi⟩ ⟨j,hj⟩) he

theorem Solves.run (hs : Solves B C D s)
    (hn : 0 < n) (hi : h ≤ n) (hj : w ≤ n)
    {g : Gauge K} {M : Array2 K h w} (hm : Small g b (graph M)) :
    let r := run B n (height g) M
    Elim.Pivot (graph M) r.val.1 (graph r.val.2) ∧ (graph M).rank = r.val.1 ∧
      (r.work:ℝ) ≤ D*(n:ℝ)^s ∧ r.peak ≤ Elim.limit (4*n) b (C*(4*n)) ∧
      solve B n M = r.val := by
  obtain ⟨t,ht,hc⟩ := hs n hn h w hi hj
  obtain ⟨v,P,⟨hx,hw,hh⟩,hp⟩ := ht K g b (graph M) hm
  let p := build B n h w
  obtain ⟨ha,hu,hz⟩ := Tape.agrees (height g) p.tape M
  let r := Rank2.UniformElim.run B n (height g) M
  have he : (r.val.1, graph r.val.2) = (v,P) := ha.trans hx
  have h₀ : Elim.Pivot (graph M) r.val.1 (graph r.val.2) := by
    rw [show r.val.1 = v from congrArg Prod.fst he,
      show graph r.val.2 = P from congrArg Prod.snd he]
    exact hp
  have ht' : r.work ≤ p.work+t := Nat.add_le_add_left (hu.le.trans hw) _
  exact ⟨h₀,h₀.rank,(Nat.cast_le.mpr ht').trans hc,hz.le.trans hh,
    (run_same B n M (fun _ => 0) (height g)).1⟩

end Rank2.UniformElim
