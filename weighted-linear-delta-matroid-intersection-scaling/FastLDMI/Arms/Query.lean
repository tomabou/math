import FastLDMI.Arms.Assembly
import FastLDMI.ScalingCode
set_option maxHeartbeats 1300000

/-! # A batch on a fixed panel

The two subprograms plugged in below are the ordinary parity search and
the resolver for chosen labels. Their execution relations are arguments,
as are all charged operations of the row evaluator.
-/
open Finset LDMI Sum Matrix
namespace FastLDMI.Arms.Query
open Polar Scaling Emit

variable {T I G L A K : Type} [Field K] [DecidableEq K] [DecidableEq G]
    [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I] [DecidableEq T]
    (tt : Axis T) (ii : Axis I) (gg : Axis G) (ll : Axis L)
    {n : ℕ} {f : A × (Labels T I → K) → (L → K)}

abbrev Ordinary (T L K : Type) :=
  Task (Mat (Axes T L) K × Finset T × ℕ) (Finset T × Finset L)
abbrev Resolve (T I L A : Type) := Task (A × Finset L) (Masks T I L)
abbrev Call (T I G L A K : Type) := Emit.Input T I G L A K × Finset T × ℕ

variable (c : Micro.Code K n f) (ord : Ordinary T L K) (res : Resolve T I L A)

/-- The five stages in order. The fixed control work counts environment and
output projections, argument tuples, calls and result references. -/
def process : Task (Call T I G L A K) (Finset T × Finset I) :=
  fun x y total => ∃ B t d s p u v w b z,
    (build tt ii gg ll c).run x.1 B u ∧
    ord (B,x.2) (t,d) v ∧
    (select K gg ll).run (x.1.1,d) s w ∧
    res (x.1.2.2.1,s) p b ∧
    (recover K tt ii ll).run (p,s) y.2 z ∧
    y.1 = t ∧ total = u+v+w+b+z+(1+2+1+3+2+2+1+2+2+1+4+2+1+2+1+2)

theorem deterministic (a : Task.Deterministic ord) (e : Task.Deterministic res) :
    Task.Deterministic (process tt ii gg ll c ord res) := by
  rintro x y y' m m'
    ⟨B,t,d,s,p,u,v,w,b,z,⟨rfl,rfl⟩,h,⟨rfl,rfl⟩,g,⟨l,rfl⟩,j,rfl⟩
    ⟨B',t',d',s',p',u',v',w',b',z',⟨rfl,rfl⟩,h',⟨rfl,rfl⟩,g',⟨l',rfl⟩,j',rfl⟩
  obtain ⟨eq,rfl⟩ := a h h'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨rfl,rfl⟩ := e g g'
  exact ⟨Prod.ext (j.trans j'.symm) (l.trans l'.symm),rfl⟩

variable [Fintype T]

structure Selected (B : Mat (Axes T L) K) (live : Finset T) (goal : ℕ)
    (t : Finset T) (d : Finset L) (g : ℕ) : Prop where
  mem : t ⊆ live
  reg : Reg B (axes t d)
  max : ∀ e, d ⊆ e → Reg B (axes t e) → e = d
  gain : t.card = 2*g
  cap : g ≤ goal
  more : g < goal → ∀ u, u ⊆ live → t ⊆ u → ∀ e, d ⊆ e → Reg B (axes u e) → u = t

variable {S : Chart T I K} {t : Finset T} {goal g : ℕ}

structure Output (S : Chart T I K) (allow : Finset I → Prop) (goal n : ℕ)
    (t : Finset T) (d : Finset I) (g : ℕ) : Prop where
  tight : S.tight t d
  allowed : allow d
  maximal : ∀ e, S.tight t e → allow e → d ⊆ e → e = d
  gain : t.card = 2*g
  cap : g ≤ goal
  exhausted : g < goal → ∀ e, d ⊆ e → S.exhaustedAt t e n

variable [Fintype G] {J : G → Type} {U : Polar.Layout T I G K} {a : Ranking G L J}
    {F : U.Ordered J} {C : Panel U.heads a.group K} {x : A} {r : Allowed U.group}
    {bin : ℕ} {d : Finset L} {p : Masks T I L}

def budget (n : ℕ) := 501000*(n+width tt ii ll)*width tt ii ll

theorem basic {v b : ℕ} (h : applies f x (endpoint C))
    (first : ord (a.toTrack.wire (U.base C),S.live,goal) (t,d) v)
    (second : res (x,a.toTrack.top d) p b) :
    Task.Under (process tt ii gg ll c ord res) (input U a x,S.live,goal)
      (t,decode p (a.toTrack.top d)) (budget tt ii ll n + v + b) := by
  obtain ⟨u,m,hu⟩ := build_run tt ii gg ll c h
  refine ⟨_,⟨_,_,_,_,_,u,v,_,b,_,m,first,⟨rfl,rfl⟩,second,⟨rfl,rfl⟩,rfl,rfl⟩,?_⟩
  have w := (select K gg ll).bounded ((a.group,a.level),d)
  have z := (recover K tt ii ll).bounded (p,(track (a.group,a.level)).top d)
  simp only [budget,width,input] at *
  ring_nf at hu w z ⊢
  omega

theorem complete {v b : ℕ} (h : applies f x (endpoint C))
    (first : ord (a.toTrack.wire (U.base C),S.live,goal) (t,d) v)
    (second : res (x,a.toTrack.top d) p b)
    (ok : Selected (a.toTrack.wire (U.base C)) S.live goal t d g)
    (u : U.Layered S r F a (U.base C))
    (resolve : U.resolved F a (a.toTrack.top d) p)
    (blank : ∀ i, (F i).support (a.blank i) = ∅)
    (cheap : U.cheap S r bin) :
    ∃ y, Task.Under (process tt ii gg ll c ord res) (input U a x,S.live,goal)
      (t,y) (budget tt ii ll n + v + b) ∧ Output S (U.allowed r) goal bin t y g := by
  obtain ⟨tight,allow,m,short⟩ := u.output ok.mem ok.reg ok.max resolve blank
  exact ⟨_,basic tt ii gg ll c ord res h first second,tight,allow,m,
    ok.gain,ok.cap,fun small => short _ cheap (ok.more small)⟩

end FastLDMI.Arms.Query
