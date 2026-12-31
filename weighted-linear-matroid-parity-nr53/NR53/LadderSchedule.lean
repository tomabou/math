import NR53.LadderParent
import NR53.LadderStay

/-! The designated old passive and any active axis in the same surviving part are the two ends of a genuine input pair after opening. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge
variable {J H' : Type} [Fintype J] {T : Family F I J} {Y : Hubs T H'}
  {x y z : I → F}
namespace EndTime
open Wedge.Ladder
variable (h : EndTime g S B c p u t)
  {r : I → ℕ} {m n : ℕ} {P : Finset J} {q : Opening Y S} {f : H' → G}
variable {o : G → Prop} (rv : Reveals g.stage S Y f o)
  {a : G}

section

include h rv

theorem old_pair_exists (m : ¬o (S.ofAxis i)) (d : g.active i)
    (w : g.point j = g.point i) (v : g.velocity j = 1) :
    ∃ e, Wedge.Ladder.Pair Y i j e ∧ f (Y.tag e) = S.ofAxis i := by
  have u := (h.group _ _).mpr w
  have l : ¬ g.active j := fun b => by have := (g.falls _).mpr b;omega
  have a : Y.ofAxis i = Y.ofAxis j := by
    have b : Y.ofAxis j ∈ {k | f k = S.ofAxis i} := (rv.parent j).trans u
    have t : Y.ofAxis i ∈ {k | f k = S.ofAxis i} := rv.parent i
    rw [rv.one_slot m,Set.mem_singleton_iff] at b t
    exact t.trans b.symm
  have b : i = Y.hub (Y.ofAxis i) ∨ j = Y.hub (Y.ofAxis j) := by
    rcases h.toOriented.star (b:=S.ofAxis i) ⟨i,rfl,d⟩ with q|q
    · right
      rw [rv.keep j (by rwa [u]),u]
      exact not_ne_iff.mp (mt (q _ u).mpr l)
    · left
      rw [rv.keep i m]
      exact (q _ rfl).mp d
  obtain ⟨e,t⟩ := Wedge.Ladder.pair a (fun e => l (e ▸ d)) b
  refine ⟨e,t,?_⟩
  rcases t with ⟨p,_⟩|⟨p,_⟩
  · rw [tag,p,rv.parent]
  · rw [tag,p,rv.parent,u]

theorem old_local (m : ¬o (S.ofAxis i)) (d : g.active i)
    (w : g.point j = g.point i) (v : g.velocity j = 1)
    (l : ∀ e, ¬o (f (Y.tag e)) → q.send (bothEnds Y e) = bothEnds Y e) :
    ∃ e, Wedge.Ladder.Pair Y i j e ∧ f (Y.tag e) = S.ofAxis i ∧
      Local (R:=Y) q f g.sign (S.ofAxis i) i {e} (axis F j) := by
  obtain ⟨e,a,b⟩ := h.old_pair_exists rv m d w v
  exact ⟨e,a,b,stay q a b (by simp [Guide.sign,(g.falls _).mpr d,v]) (l _ (by rwa [b]))⟩

end

/-! Local identities required at a simultaneous opening. The price rule forces a single old active pivot in each disappearing part. -/
section

structure Return (g : Guide E) (q : Opening Y S) (f : H' → G) (o : G → Prop) : Prop where
  family : Reveals g.stage S Y f o
  adj : q.adj C.c = T.c
  enough : Release S g.sign (Opening.pieces q f)
  single : ∀ e, ¬o (f (Y.tag e)) → q.send (bothEnds Y e) = bothEnds Y e
  polarity : ∀ k, o k → ∀ i, S.ofAxis i = k → g.sign i = if S.hub k = i then 1 else -1
  expose : ∀ k, o k → ∀ x ∈ Opening.pieces q f k,
    Exposure g.sign 0 0 0 x (focus (S.hub k) x)
  place : ∀ k, ∀ x ∈ Opening.pieces q f k, OnAxes {i | S.ofAxis i = k} x

namespace Return
variable (d : Return (Y:=Y) g q f o)
include d
theorem sole (u : o (S.ofAxis i)) (v : g.active i) : S.hub (S.ofAxis i) = i := by
  by_contra t
  have w := d.polarity _ u _ rfl
  simp [Guide.sign,(g.falls _).mpr v,t] at w

theorem rest (u : o (S.ofAxis i)) (v : g.active i)
    (a : S.ofAxis j = S.ofAxis i) (b : j ≠ i) : g.velocity j = 1 := by
  have w := d.polarity _ u _ a
  rw [d.sole u v,ite_eq_right (Ne.symm b),Guide.sign] at w
  omega

include h in
theorem restored (u : o (S.ofAxis i)) (v : g.active i)
    (w : g.point j = g.point i) (p₀ : g.velocity j = 1) (e : z j ≠ 0) :
    ∃ (P : Finset J) (b : I → F), Distinct Y {k | f k = S.ofAxis i} P ∧
      g.Passive b ∧ z ⬝ᵥ b ≠ 0 ∧ Local (R:=Y) q f g.sign (S.ofAxis i) i P b := by
  have m := h.restored d.enough (S.ofAxis i)
  rw [leaves_set,d.sole u v] at m
  have a := d.expose _ u
  rw [d.sole u v] at a
  have r : i ≠ j := by
    rintro rfl
    have := (g.falls _).mpr v
    omega
  obtain ⟨P,b,t,l,k,y⟩ := opened q (Submodule.span_le.mpr m) a
    (d.place _) rfl ((h.group _ _).mpr w) r e
  exact ⟨P,b,t,fun _ e => d.rest u v (l _ e).1 (l _ e).2,k,y⟩
end Return

end

/-! A single grant per active rank, chosen before any cut is specified, works simultaneously for all initial intervals. No search oracle is supplied to the costed program by this existence lemma. -/
section
variable (d : Return (Y:=Y) g q f o)

structure Grant (g : Guide E) (q : Opening Y S) (f : H' → G) (o : G → Prop)
    (r : I → ℕ) (i : I) (P : Finset J) : Prop where
  distinct : Distinct Y {k | f k = S.ofAxis i} P
  surviving : ¬o (S.ofAxis i) → ∃ e j, P = {e} ∧ Wedge.Ladder.Pair Y i j e ∧
    g.velocity j = 1
  proof : ∃ (m : ℕ) (z b : I → F),
    (∀ l, g.active l → g.point l = g.point i → m ≤ r l) ∧ FromLeft g r m z ∧
    g.Passive b ∧ z ⬝ᵥ b ≠ 0 ∧ Local (R:=Y) q f g.sign (S.ofAxis i) i P b

def Schedule (g : Guide E) (q : Opening Y S) (f : H' → G) (o : G → Prop)
    (r : I → ℕ) (Z : I → Finset J) := ∀ i, g.active i → Grant g q f o r i (Z i)

def sufficient (g : Guide E) (r : I → ℕ) (Z : I → Finset J) (n : ℕ) (P : Finset J) :=
  ∀ i, g.active i → r i < n → Z i ⊆ P

include h d
theorem schedule (l : Ranked g r) : ∃ Z, Schedule g q f o r Z := by
  have m (i) : ∃ P, g.active i → Grant g q f o r i P := by
    by_cases a : g.active i
    · obtain ⟨j,m,z,w,v,e,u,t⟩ := l i a
      by_cases b : o (S.ofAxis i)
      · obtain ⟨P,y,p,v,l,r⟩ := d.restored h b a w v t
        exact ⟨P,fun _ => ⟨p,fun a => False.elim (a b),m,z,y,e,u,v,l,r⟩⟩
      obtain ⟨k,t',f₀,p⟩ := h.old_local d.family b a w v d.single
      refine ⟨{k},fun _ => ⟨?_,fun _ => ⟨k,j,rfl,t',v⟩,
        m,z,axis F j,e,u,Guide.passive_ax v,by rwa [dot_axis],p⟩⟩
      intro e l
      obtain rfl := mem_singleton.mp l
      exact ⟨f₀,fun _ q _ => (mem_singleton.mp q).symm⟩
    · exact ⟨∅,fun m => False.elim (a m)⟩
  choose Z h using m
  exact ⟨Z,h⟩

theorem first_part {Z : I → Finset J} (s : Schedule g q f o r Z)
    (m : sufficient g r Z n P) : Prefix (R:=Y) q f P g.sign 1 g.active r n := by
  apply h.ladder d.family.parent d.adj
  intro i a u
  obtain ⟨k,z,b,x,f,t,e,y⟩ := (s i a).proof
  exact ⟨k,z,b,x,f,t,e,y _ (m i a u)⟩

end

end EndTime

end NR53.Skew.Hubs
