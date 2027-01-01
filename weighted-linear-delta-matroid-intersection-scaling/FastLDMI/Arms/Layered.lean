import FastLDMI.Arms.Transfer

/-! # The fixed root query on ordinary pairs -/
open Finset LDMI
namespace FastLDMI.Polar.Layout
open FastLDMI.Arms

variable {T I G K L : Type} [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I]
    [Fintype G] [DecidableEq G] [Field K] [Fintype L] [DecidableEq L]
    {J : G → Type} (U : Layout T I G K)

structure Layered (S : Chart T I K) (A : Allowed U.group) (F : U.Ordered J)
    (a : Ranking G L J) (B : Mat (Axes T L) K) : Prop where
  model : U.Models S
  exact : U.represent S A F
  compiles : ∀ t, t ⊆ S.live → Implements a t F (U.gate t) B
  nonempty : ∀ i v, (F i).support v = ∅ → (F i).level v = 0

variable {U} {S : Chart T I K} {t : Finset T} {A : Allowed U.group}
    {F : U.Ordered J} {a : Ranking G L J} {B : Mat (Axes T L) K}
    {d : Finset L} {n : ℕ} {j : ∀ i, J i}

namespace Layered
variable (u : U.Layered S A F a B)
include u

omit [DecidableEq L] in
theorem alt : Alt (a.toTrack.wire B) :=
  a.toTrack.wire_alt (u.compiles ∅ (empty_subset _)).alt

theorem read (live : t ⊆ S.live) (r : Reg (a.toTrack.wire B) (axes t d))
    (m : ∀ e, d ⊆ e → Reg (a.toTrack.wire B) (axes t e) → e = d) :
    ∃ j, a.Encoded d j ∧ U.Found S F t j := by
  have c := u.compiles t live
  obtain ⟨p,j,k,h⟩ := c.read r
  exact ⟨j,k,live,h,c.maximal p k m⟩

theorem exhausted (hit : Reg (a.toTrack.wire B) (axes t d))
    (e : a.Encoded d j)
    (m : ∀ v, v ⊆ S.live → t ⊆ v → ∀ b, d ⊆ b →
      Reg (a.toTrack.wire B) (axes v b) → v = t) :
    U.noMore S F t j := by
  intro v live w k high pass
  have p := ((u.compiles t (w.trans live)).read hit).1
  obtain ⟨b,s,_,r⟩ := (u.compiles v live).extend p e high pass
  exact m v live w b s r

theorem real_maximum (live : t ⊆ S.live) (r : Reg (a.toTrack.wire B) (axes t d))
    (m : ∀ e, d ⊆ e → Reg (a.toTrack.wire B) (axes t e) → e = d) :
    ∃ j, a.Encoded d j ∧ S.tight t (U.realSupport F j) ∧ U.allowed A (U.realSupport F j) ∧
      (∀ x, S.tight t x → U.allowed A x → U.realSupport F j ⊆ x → x = U.realSupport F j) ∧
      (∀ n, U.cheap S A n → (∀ v, v ⊆ S.live → t ⊆ v → ∀ b, d ⊆ b →
          Reg (a.toTrack.wire B) (axes v b) → v = t) →
        ∀ x, U.realSupport F j ⊆ x → S.exhaustedAt t x n) := by
  obtain ⟨j,e,w⟩ := u.read live r m
  obtain ⟨_,use,ok⟩ := w.read u.model u.exact
  exact ⟨j,e,ok,use,fun x => w.maximal_allowed u.model u.exact,
    fun _ cover short _ => w.exhausted u.model u.exact cover (u.exhausted r e short)⟩

theorem empty_case (cover : U.cheap S A n)
    (m : ∀ v, v ⊆ S.live → ∀ b, Reg (a.toTrack.wire B) (axes v b) → v = ∅)
    (t : Finset T) (f : Finset I) : S.exhaustedAt t f n := by
  apply u.model.exhausted_empty u.exact cover
  intro v live k h
  obtain ⟨b,x⟩ := (u.compiles v live).exists_iff.mpr ⟨k,h⟩
  exact m v live b x

theorem neutral [∀ i, Fintype (J i)] (clean : ∀ b, S.tight ∅ b → b = ∅)
    (r : Reg (a.toTrack.wire B) (axes ∅ d)) : d = ∅ := by
  have live := empty_subset S.live
  have c := u.compiles ∅ live
  obtain ⟨_,j,e,p⟩ := c.read r
  obtain ⟨k,h,b⟩ := (u.exact ∅ live).realize (u.model.gate_context _) p
  obtain ⟨bits,_,z⟩ := u.model.real_unpack live b
  rw [clean _ z] at bits
  have small (i) : (F i).level (k i) = 0 := by
    apply u.nonempty
    change F.supports k i = ∅
    rw [← bits]
    ext x
    simp [labels,Arms.parts]
  apply eq_empty_of_forall_notMem
  intro x m
  obtain ⟨y,q,_⟩ := Track.top_exists m a.toTrack
  have positive := ((e y).mp q).height_eq
  rw [← c.levels] at positive
  have b := small (a.group y)
  rcases h (a.group y) with eq|gt
  · rw [eq,b] at positive
    omega
  unfold Flag.improves at gt
  omega

end Layered
end FastLDMI.Polar.Layout
