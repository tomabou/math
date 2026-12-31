import Rank2.OnlineMatrix.Online

/-! The multiplication interpreter runs exactly the ordinal trace used
by the reference proof. Reindexing is performed only at the two ends. -/
set_option autoImplicit false
namespace Rank2.Online.Ordinal
open UniformMM
variable {I J T K : Type} [Field K] [DecidableEq K]
    [Address I] [Address J] [Address T] [Listing I] [Listing J] [Listing T]
    [Fintype I] [Fintype J] [Fintype T] (B : Config) (n : ℕ)
    {N c : ℕ}

theorem trace_mul {a b d : ℕ} (x : Array2 K a d) (y : Array2 K d b) (f : K → ℕ) :
    let p := B.build n a b d
    let r := p.code.run f (graph x,graph y)
    let t := B.run n f x y
    graph t.val = r.val ∧ t.work = p.work+r.work ∧ t.peak = r.peak := by
  let p := B.build n a b d
  obtain ⟨hv,hw,hp⟩ := Tape.agrees f p.tape (x,y)
  exact ⟨hv,congrArg (p.work+·) hw,hp⟩

set_option maxHeartbeats 800000 in
theorem onMul_ok (hc : 8+Listing.fee I+Listing.fee J+Listing.fee T ≤ c)
    (f : K → ℕ) {x : Storage (MM.Args I J T) K} {y : MM.Args I J T K}
    (hx : Rep N (MM.Args I J T) x y) :
    Sim N c 0 (Mat I J) (onMul B n f x) ((product B n I J T).run f y) := by
  let u := Names.fixed I
  let v := Names.fixed J
  let z := Names.fixed T
  let a := pack u z x.1
  let b := pack z v x.2
  let p := B.build n u.n v.n z.n
  let t := B.run n f a.val b.val
  let r := unpack u v t.val
  let D := area u.n v.n z.n
  let S := spent u.n v.n z.n
  let q := p.code.run f (graph a.val,graph b.val)
  let R := N+(3*(p.work+D)+S+q.work)
  have hn : D ≤ R := by unfold R; omega
  have hu : u.n ≤ R := le_trans (by unfold D area rect;omega) hn
  have hv : v.n ≤ R := le_trans (by unfold D area rect;omega) hn
  have hx' := hx.mono (show N ≤ R by unfold R;omega)
  obtain ⟨ha,hwa,-⟩ := pack_ok u z hx'.1
  obtain ⟨hb,hwb,-⟩ := pack_ok z v hx'.2
  obtain ⟨hr,hw,hp⟩ := trace_mul B n a.val b.val f
  obtain ⟨hs,hsw,-⟩ := unpack_ok u v t.val hu hv
  have he : (product B n I J T).run f y =
      ⟨(Matrix.of q.val).submatrix u.eqv.symm v.eqv.symm,
        3*(p.work+D)+S+q.work,q.peak⟩ := by
    unfold q a b
    rw [ha,hb]
    exact run_matmul u v z p f (Matrix.of y.1) (Matrix.of y.2)
  rw [he]
  dsimp only [onMul]
  rw [show (Names.index I).val = u from Names.index_val I,
    show (Names.index J).val = v from Names.index_val J,
    show (Names.index T).val = z from Names.index_val T]
  refine ⟨?_,hp,?_⟩
  · have he' : graph t.val = Matrix.of q.val := hr
    rw [he'] at hs
    exact hs
  · change Credit N c 0 (3*(p.work+D)+S+q.work)
      ((Names.index I).work+(Names.index J).work+(Names.index T).work+
        (a.work+b.work+r.work)+t.work+512)
    rw [show t.work = p.work+q.work from hw]
    apply payment (by omega) (by unfold area rect;omega) (index_three I J T hc hn)
    apply (Nat.add_le_add (Nat.add_le_add hwa hwb) hsw).trans
    rw [← Nat.add_mul,← Nat.add_mul,← Nat.mul_add,← Nat.mul_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))

@[macro_inline] def mul (hc : 8+Listing.fee I+Listing.fee J+Listing.fee T ≤ c) :
    EC (product B n I J T) c 0 where
  run := onMul B n
  ok := fun f _ _ hx => onMul_ok B n hc f hx
  same := same_mul B n

end Rank2.Online.Ordinal

