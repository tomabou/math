import Rank2.OnlineMatrix.Online

/-! Selected inverse and rank. The tape is constructed once, and both
output components are read from the same run of it. -/
set_option autoImplicit false
namespace Rank2.Online.Ordinal
open UniformMM
variable {I J K : Type} [Field K] [DecidableEq K]
    [Address I] [Address J] [Listing I] [Listing J]
    [Fintype I] [Fintype J] (B : Config) (n : ℕ)
    {N c : ℕ}

theorem trace_gauss {a b : ℕ} (x : Array2 K a b) (f : K → ℕ) :
    let p := UniformElim.build B n a b
    let r := p.code.run f (graph x)
    let t := UniformElim.run B n f x
    t.val.1 = r.val.1 ∧ graph t.val.2 = r.val.2 ∧ t.work = p.work+r.work ∧
      t.peak = r.peak := by
  let p := UniformElim.build B n a b
  obtain ⟨hv,hw,hp⟩ := Tape.agrees f p.tape x
  exact ⟨congrArg Prod.fst hv,congrArg Prod.snd hv,congrArg (p.work+·) hw,hp⟩

set_option maxHeartbeats 600000 in
theorem onGauss_ok (hc : 8+Listing.fee I+Listing.fee J ≤ c)
    (f : K → ℕ) {x : Storage (Mat I J) K} {y : Mat I J K}
    (hx : Rep N (Mat I J) x y) :
    Sim N c 0 (Elim.Answer I J) (onGauss B n f x) ((inverse B n I J).run f y) := by
  let u := Names.fixed I
  let v := Names.fixed J
  let a := pack u v x
  let p := UniformElim.build B n u.n v.n
  let t := UniformElim.run B n f a.val
  let r := unpack v u t.val.2
  let D := two u.n v.n
  let S := spent₂ u.n v.n
  let q := p.code.run f (graph a.val)
  let R := N+(3*(p.work+D)+S+q.work)
  have hn : D ≤ R := by unfold R;omega
  have hu : u.n ≤ R := le_trans (by unfold D two rect;omega) hn
  have hv : v.n ≤ R := le_trans (by unfold D two rect;omega) hn
  have hx' := hx.mono (show N ≤ R by unfold R;omega)
  obtain ⟨ha,hwa,-⟩ := pack_ok u v hx'
  obtain ⟨hk,hr,hw,hp⟩ := trace_gauss B n a.val f
  obtain ⟨hs,hsw,-⟩ := unpack_ok v u t.val.2 hv hu
  have he : (inverse B n I J).run f y =
      ⟨(q.val.1,(Matrix.of q.val.2).submatrix v.eqv.symm u.eqv.symm),
        3*(p.work+D)+S+q.work,q.peak⟩ := by
    unfold q a
    rw [ha]
    exact run_solve u v p f (Matrix.of y)
  rw [he]
  dsimp only [onGauss]
  rw [show (Names.index I).val = u from Names.index_val I,
    show (Names.index J).val = v from Names.index_val J]
  refine ⟨⟨hk,?_⟩,hp,?_⟩
  · have he' : graph t.val.2 = Matrix.of q.val.2 := hr
    rw [he'] at hs
    exact hs
  · change Credit N c 0 (3*(p.work+D)+S+q.work)
      ((Names.index I).work+(Names.index J).work+(a.work+r.work)+t.work+512)
    rw [show t.work = p.work+q.work from hw]
    apply payment (by omega) (by unfold two rect;omega) (index_two I J hc hn)
    apply (Nat.add_le_add hwa hsw).trans
    rw [← Nat.add_mul,← Nat.mul_add]
    exact le_rfl

@[macro_inline] def gauss (hc : 8+Listing.fee I+Listing.fee J ≤ c) :
    EC (inverse B n I J) c 0 where
  run := onGauss B n
  ok := fun f _ _ hx => onGauss_ok B n hc f hx
  same := same_gauss B n

end Rank2.Online.Ordinal

