import LDMI.Scalars

/-! Field accessors and constructors. These are compositions of
product instructions and the representation views in Records. -/
namespace LDMI.Prog
variable {K W Γ V E X Y : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {a i : ℕ}

def mate {u : Γ → Frame V} (p : Prog m a i u) :
    Prog m a (i+10) (fun z => (u z).mate) := (p.unpack .frame).fst
def real {u : Γ → Frame V} (p : Prog m a i u) :
    Prog m a (i+15) (fun z => (u z).real) := (p.unpack .frame).snd.fst
def req {u : Γ → Frame V} (p : Prog m a i u) :
    Prog m a (i+20) (fun z => (u z).req) := (p.unpack .frame).snd.snd.fst
def bank {u : Γ → Frame V} (p : Prog m a i u) :
    Prog m a (i+20) (fun z => (u z).bank) := (p.unpack .frame).snd.snd.snd
def mkFrame {d1 d2 d3 d4 k1 k2 k3 k4 : ℕ}
    {u1 : Γ → V → V} (p1 : Prog m d1 k1 u1)
    {u2 : Γ → Finset V} (p2 : Prog m d2 k2 u2)
    {u3 : Γ → Finset V} (p3 : Prog m d3 k3 u3)
    {u4 : Γ → Finset V} (p4 : Prog m d4 k4 u4)
    : Prog m (max d1 (max d2 (max d3 d4))) ((k1+(k2+(k3+k4+2)+2)+2)+5)
      (fun z => (⟨u1 z,u2 z,u3 z,u4 z⟩ : Frame V)) :=
  (p1.pair (p2.pair (p3.pair p4))).pack .frame

def cuts {u : Γ → Dual V W} (p : Prog m a i u) :
    Prog m a (i+10) (fun z => (u z).cuts) := (p.unpack .dual).fst
def inside {u : Γ → Dual V W} (p : Prog m a i u) :
    Prog m a (i+15) (fun z => (u z).inside) := (p.unpack .dual).snd.fst
def q {u : Γ → Dual V W} (p : Prog m a i u) :
    Prog m a (i+20) (fun z => (u z).q) := (p.unpack .dual).snd.snd.fst
def price {u : Γ → Dual V W} (p : Prog m a i u) :
    Prog m a (i+20) (fun z => (u z).a) := (p.unpack .dual).snd.snd.snd
def mkDual {d1 d2 d3 d4 k1 k2 k3 k4 : ℕ}
    {u1 : Γ → Finset V} (p1 : Prog m d1 k1 u1)
    {u2 : Γ → V → Finset V} (p2 : Prog m d2 k2 u2)
    {u3 : Γ → V → W} (p3 : Prog m d3 k3 u3)
    {u4 : Γ → V → W} (p4 : Prog m d4 k4 u4)
    : Prog m (max d1 (max d2 (max d3 d4))) ((k1+(k2+(k3+k4+2)+2)+2)+5)
      (fun z => (⟨u1 z,u2 z,u3 z,u4 z⟩ : Dual V W)) :=
  (p1.pair (p2.pair (p3.pair p4))).pack .dual

def F {u : Γ → State V K W} (p : Prog m a i u) :
    Prog m a (i+10) (fun z => (u z).F) := (p.unpack .state).fst
def S {u : Γ → State V K W} (p : Prog m a i u) :
    Prog m a (i+15) (fun z => (u z).S) := (p.unpack .state).snd.fst
def dual {u : Γ → State V K W} (p : Prog m a i u) :
    Prog m a (i+20) (fun z => (u z).d) := (p.unpack .state).snd.snd.fst
def matrix {u : Γ → State V K W} (p : Prog m a i u) :
    Prog m a (i+20) (fun z => (u z).A) := (p.unpack .state).snd.snd.snd
def mkState {d1 d2 d3 d4 k1 k2 k3 k4 : ℕ}
    {u1 : Γ → Finset V} (p1 : Prog m d1 k1 u1)
    {u2 : Γ → Finset V} (p2 : Prog m d2 k2 u2)
    {u3 : Γ → Dual V W} (p3 : Prog m d3 k3 u3)
    {u4 : Γ → Mat V K} (p4 : Prog m d4 k4 u4)
    : Prog m (max d1 (max d2 (max d3 d4))) ((k1+(k2+(k3+k4+2)+2)+2)+5)
      (fun z => (⟨u1 z,u2 z,u3 z,u4 z⟩ : State V K W)) :=
  (p1.pair (p2.pair (p3.pair p4))).pack .state

def frame {u : Γ → Problem V K W} (p : Prog m a i u) :
    Prog m a (i+10) (fun z => (u z).f) := (p.unpack .problem).fst
def origin {u : Γ → Problem V K W} (p : Prog m a i u) :
    Prog m a (i+15) (fun z => (u z).M) := (p.unpack .problem).snd.fst
def cost {u : Γ → Problem V K W} (p : Prog m a i u) :
    Prog m a (i+15) (fun z => (u z).c) := (p.unpack .problem).snd.snd
def mkProblem {d1 d2 d3 k1 k2 k3 : ℕ}
    {u1 : Γ → Frame V} (p1 : Prog m d1 k1 u1)
    {u2 : Γ → Mat V K} (p2 : Prog m d2 k2 u2)
    {u3 : Γ → V → W} (p3 : Prog m d3 k3 u3)
    : Prog m (max d1 (max d2 d3)) ((k1+(k2+k3+2)+2)+5)
      (fun z => (⟨u1 z,u2 z,u3 z⟩ : Problem V K W)) :=
  (p1.pair (p2.pair p3)).pack .problem

def keys {u : Γ → Menu V} (p : Prog m a i u) :
    Prog m a (i+10) (fun z => (u z).keys) := (p.unpack .menu).fst
def menuLt {u : Γ → Menu V} (p : Prog m a i u) :
    Prog m a (i+15) (fun z => (u z).lt) := (p.unpack .menu).snd.fst
def path {u : Γ → Menu V} (p : Prog m a i u) :
    Prog m a (i+15) (fun z => (u z).path) := (p.unpack .menu).snd.snd
def mkMenu {d1 d2 d3 k1 k2 k3 : ℕ}
    {u1 : Γ → Finset V} (p1 : Prog m d1 k1 u1)
    {u2 : Γ → V → V → Bool} (p2 : Prog m d2 k2 u2)
    {u3 : Γ → V → Finset V} (p3 : Prog m d3 k3 u3)
    : Prog m (max d1 (max d2 d3)) ((k1+(k2+k3+2)+2)+5)
      (fun z => (⟨u1 z,u2 z,u3 z⟩ : Menu V)) :=
  (p1.pair (p2.pair p3)).pack .menu

def guide {u : Γ → Wood V} (p : Prog m a i u) :
    Prog m a (i+10) (fun z => (u z).guide) := (p.unpack .wood).fst
def roots {u : Γ → Wood V} (p : Prog m a i u) :
    Prog m a (i+15) (fun z => (u z).roots) := (p.unpack .wood).snd.fst
def seen {u : Γ → Wood V} (p : Prog m a i u) :
    Prog m a (i+20) (fun z => (u z).seen) := (p.unpack .wood).snd.snd.fst
def rev {u : Γ → Wood V} (p : Prog m a i u) :
    Prog m a (i+25) (fun z => (u z).rev) := (p.unpack .wood).snd.snd.snd.fst
def par {u : Γ → Wood V} (p : Prog m a i u) :
    Prog m a (i+30) (fun z => (u z).par) := (p.unpack .wood).snd.snd.snd.snd.fst
def ent {u : Γ → Wood V} (p : Prog m a i u) :
    Prog m a (i+35) (fun z => (u z).ent) := (p.unpack .wood).snd.snd.snd.snd.snd.fst
def own {u : Γ → Wood V} (p : Prog m a i u) :
    Prog m a (i+40) (fun z => (u z).own) := (p.unpack .wood).snd.snd.snd.snd.snd.snd.fst
def active {u : Γ → Wood V} (p : Prog m a i u) :
    Prog m a (i+45) (fun z => (u z).active) := (p.unpack .wood).snd.snd.snd.snd.snd.snd.snd.fst
def order {u : Γ → Wood V} (p : Prog m a i u) :
    Prog m a (i+45) (fun z => (u z).lt) := (p.unpack .wood).snd.snd.snd.snd.snd.snd.snd.snd
def mkWood {d1 d2 d3 d4 d5 d6 d7 d8 d9 k1 k2 k3 k4 k5 k6 k7 k8 k9 : ℕ}
    {u1 : Γ → V → Menu V} (p1 : Prog m d1 k1 u1)
    {u2 : Γ → Finset V} (p2 : Prog m d2 k2 u2)
    {u3 : Γ → Finset V} (p3 : Prog m d3 k3 u3)
    {u4 : Γ → Finset V} (p4 : Prog m d4 k4 u4)
    {u5 : Γ → V → V} (p5 : Prog m d5 k5 u5)
    {u6 : Γ → V → V} (p6 : Prog m d6 k6 u6)
    {u7 : Γ → V → V} (p7 : Prog m d7 k7 u7)
    {u8 : Γ → Finset V} (p8 : Prog m d8 k8 u8)
    {u9 : Γ → V → V → Bool} (p9 : Prog m d9 k9 u9)
    : Prog m (max d1 (max d2 (max d3 (max d4 (max d5 (max d6 (max d7 (max d8 d9)))))))) ((k1+(k2+(k3+(k4+(k5+(k6+(k7+(k8+k9+2)+2)+2)+2)+2)+2)+2)+2)+5)
      (fun z => (⟨u1 z,u2 z,u3 z,u4 z,u5 z,u6 z,u7 z,u8 z,u9 z⟩ : Wood V)) :=
  (p1.pair (p2.pair (p3.pair (p4.pair (p5.pair (p6.pair (p7.pair (p8.pair p9)))))))).pack .wood

def lost {u : Γ → Extension V} (p : Prog m a i u) :
    Prog m a (i+10) (fun z => (u z).lost) := (p.unpack .extension).fst
def bud {u : Γ → Extension V} (p : Prog m a i u) :
    Prog m a (i+15) (fun z => (u z).bud) := (p.unpack .extension).snd.fst
def backward {u : Γ → Extension V} (p : Prog m a i u) :
    Prog m a (i+20) (fun z => (u z).rev) := (p.unpack .extension).snd.snd.fst
def parent {u : Γ → Extension V} (p : Prog m a i u) :
    Prog m a (i+25) (fun z => (u z).parent) := (p.unpack .extension).snd.snd.snd.fst
def entry {u : Γ → Extension V} (p : Prog m a i u) :
    Prog m a (i+30) (fun z => (u z).entry) := (p.unpack .extension).snd.snd.snd.snd.fst
def menu {u : Γ → Extension V} (p : Prog m a i u) :
    Prog m a (i+35) (fun z => (u z).menu) := (p.unpack .extension).snd.snd.snd.snd.snd.fst
def newLt {u : Γ → Extension V} (p : Prog m a i u) :
    Prog m a (i+35) (fun z => (u z).lt) := (p.unpack .extension).snd.snd.snd.snd.snd.snd
def mkExtension {d1 d2 d3 d4 d5 d6 d7 k1 k2 k3 k4 k5 k6 k7 : ℕ}
    {u1 : Γ → Finset V} (p1 : Prog m d1 k1 u1)
    {u2 : Γ → V} (p2 : Prog m d2 k2 u2)
    {u3 : Γ → Bool} (p3 : Prog m d3 k3 u3)
    {u4 : Γ → V} (p4 : Prog m d4 k4 u4)
    {u5 : Γ → V} (p5 : Prog m d5 k5 u5)
    {u6 : Γ → Menu V} (p6 : Prog m d6 k6 u6)
    {u7 : Γ → V → V → Bool} (p7 : Prog m d7 k7 u7)
    : Prog m (max d1 (max d2 (max d3 (max d4 (max d5 (max d6 d7)))))) ((k1+(k2+(k3+(k4+(k5+(k6+k7+2)+2)+2)+2)+2)+2)+5)
      (fun z => (⟨u1 z,u2 z,u3 z,u4 z,u5 z,u6 z,u7 z⟩ : Extension V)) :=
  (p1.pair (p2.pair (p3.pair (p4.pair (p5.pair (p6.pair p7)))))).pack .extension

def wideA {u : Γ → Wide V K W} (p : Prog m a i u) :
    Prog m a (i+10) (fun z => (u z).A) := (p.unpack .wide).fst
def widePrice {u : Γ → Wide V K W} (p : Prog m a i u) :
    Prog m a (i+15) (fun z => (u z).a) := (p.unpack .wide).snd.fst
def partner {u : Γ → Wide V K W} (p : Prog m a i u) :
    Prog m a (i+15) (fun z => (u z).m) := (p.unpack .wide).snd.snd
def mkWide {d1 d2 d3 k1 k2 k3 : ℕ}
    {u1 : Γ → Mat V K} (p1 : Prog m d1 k1 u1)
    {u2 : Γ → V → W} (p2 : Prog m d2 k2 u2)
    {u3 : Γ → V → V} (p3 : Prog m d3 k3 u3)
    : Prog m (max d1 (max d2 d3)) ((k1+(k2+k3+2)+2)+5)
      (fun z => (⟨u1 z,u2 z,u3 z⟩ : Wide V K W)) :=
  (p1.pair (p2.pair p3)).pack .wide

def leftMat {u : Γ → Input E X Y K W} (p : Prog m a i u) :
    Prog m a (i+10) (fun z => (u z).left) := (p.unpack .input).fst
def tl {u : Γ → Input E X Y K W} (p : Prog m a i u) :
    Prog m a (i+15) (fun z => (u z).tl) := (p.unpack .input).snd.fst
def rightMat {u : Γ → Input E X Y K W} (p : Prog m a i u) :
    Prog m a (i+20) (fun z => (u z).right) := (p.unpack .input).snd.snd.fst
def tr {u : Γ → Input E X Y K W} (p : Prog m a i u) :
    Prog m a (i+25) (fun z => (u z).tr) := (p.unpack .input).snd.snd.snd.fst
def weight {u : Γ → Input E X Y K W} (p : Prog m a i u) :
    Prog m a (i+25) (fun z => (u z).w) := (p.unpack .input).snd.snd.snd.snd

end LDMI.Prog
