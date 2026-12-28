import GMP.Four.Witness

/-!
# Localization in the partition with one color omitted

If a free edge on the path has a different bit, the cut must
bracket it with two edges. Use an earlier localization to connect
these edges in a common witness. Its path would touch the free
edge.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

def Local (m : Scene V E U Y C) (i : ℕ) :=
  ∀ {b u v x}, m.Same i b u v → m.T.Uses u v x → m.Free i x → m.Same i b u (m.T.loc x)

theorem local_step (h : m.Sound) (prev : m.Below i)
    (earlier : ∀ d < i, m.Local d) : m.Local i := by
  intro b u v x eq path free A lt ok
  by_contra bad
  have miss := free.unused _ lt
  obtain ⟨r,s,d,pr,ps,mid⟩ := Support.bracket path miss (eq A lt ok) bad
  have small := (h.lower d).trans lt
  have e := Same.le eq small.le
  have a := earlier (m.base A) small e pr (h.free d)
  have g := earlier (m.base A) small e ps (h.free d.swap)
  obtain ⟨y,yA,hy⟩ := pick h d ok
  have z := yA.covers (r := x) h d prev small (b := b) (a.symm.trans g) hy
    (fun k => miss (k.symm ▸ d.1)) (fun k => miss (k.symm ▸ d.2.1)) mid (free.le small.le)
  exact free.missed y (yA.level.trans_lt small) z

theorem localize (h : m.Sound) (prev : m.Below i) : m.Local i := by
  induction i using Nat.strong_induction_on with
  | h i ih => exact local_step h prev (fun _ lt => ih _ lt (prev.le lt.le))

theorem Quiet.position (q : m.Quiet Q i) (h : m.Sound) (prev : m.Below i)
    (xq : m.T.Inside Q x) (free : m.Free i x) (hu : Q u) :
    m.Same i b u (m.T.loc x) := by
  obtain ⟨v,hv,w,hw,path⟩ := xq
  exact (q.same hu hv).trans (localize h prev (q.same hv hw) path free)

theorem Quiet.parts (q : m.Quiet Q i) (h : m.Sound) (prev : m.Below i)
    (xq : m.T.Inside Q x) (zq : m.T.Inside Q z)
    (fx : m.Free i x) (fz : m.Free i z) : m.parts i b x z := by
  obtain ⟨u,hu,_⟩ := id xq
  exact (q.position (b := b) h prev xq fx hu).symm.trans (q.position h prev zq fz hu)

theorem Quiet.ends (q : m.Quiet Q i) (h : m.Sound) (prev : m.Below i)
    (a : (m.rep A).Duo x z) (lt : m.base A < i)
    (xq : m.T.Inside Q x) (zq : m.T.Inside Q z) :
    m.parts (m.base A) b x z :=
  (q.le lt.le).parts h (prev.le lt.le) xq zq (h.free a) (h.free a.swap)

end Scene
end GMP.Four
