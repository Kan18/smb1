/-!
# Who has the screen far behind him comes late: the arithmetic

The screen follows him at 116 pixels or nearer. It stays behind only while `$785` runs, for 15 movements after a wall has pushed him, and a push stops him. So distance costs time. Nothing here is about the ROM:
`Go` is what one run of his routine may do to the numbers of a `Spot`, `Push` what the push does.

* `x` is his place in 1/256 pixel, `l` the screen's left edge in pixels, `s` his speed as 256·`$57` + `$705` with its sign, `k` is `$785`. His acceleration is doubled while he does not face where he goes (`$33` ≠ `$45`).
  `owes` counts that: 1 if it is so, and 1 more if he stands with `$45` = 3 (left and right pressed together, then a skid). With `s` + 152·`owes` a cold movement gives at most 304 below speed 25, a warm one 416; with
  `s` + 40·`owes` both give at most 416. From speed 25 on it is 456. `warm`: `$703` ≠ 0 or `$700` ≥ 28. `quick`: he has been stopped, but `$700` is still 25 or more, so the next movement in the air may give 456.
* `Lagging m a`: `a` is reached in at most `m` movements. Kept are the place `x0` and the edge `l0` at the last push, and the number `j` of movements since then. `Kind.lift j` and `Kind.way j` are the greatest speed and
  way after `j` movements from a stand. `from_`, `to_` value a distance in place: a pixel beyond 116 is worth 384, for a push inside a wall gives a pixel of place and one of distance in a movement that could have been 640;
  a pixel below 116 is worth less, for the screen gives those back for nothing.
* `Lagging.go`: one movement. `Lagging.late`: the result.

The numbers of the level are in `Course`: the pixel where he starts, and the last pixel where a wall can have pushed him to. The distance at the start must be 56 or less.
-/
namespace Smb.Level.Play.Lag

/-! ## The numbers -/

/-- The value of `-1 - n` pixels, after a push while `$703` = 0 … -/
def coldT : Array Int := #[-384, -768, -1152, -1536, -1920, -2304, -2688, -3072, -3456, -3840, -4224, -4608, -4992, -5376, -5760, -6144, -6528, -6912, -7296, -7680, -8064, -8448, -8832, -9072, -9072, -9168, -9168, -9232, -9232, -9264, -9264, -9264, -9280]
/-- … and otherwise. -/
def hotT : Array Int := #[-384, -768, -1152, -1536, -1920, -2304, -2688, -3072, -3456, -3840, -4224, -4608, -4992, -5376, -5760, -6144, -6528, -6816, -6816, -6944, -6944, -7040, -7040, -7104, -7104, -7136, -7136, -7136, -7152]
/-- What is lost for certain by who starts from a stand. -/
def begin_ : Int := -9664

def worth (T : Array Int) (e : Int) : Int := if 0 ≤ e then min (384 * e) 47168 else T.getD ((-1 - e).toNat) (T.getD (T.size - 1) 0)

structure Course where
  /-- His place at the start, in 1/256 pixel. -/
  start : Int
  /-- The last pixel to which a wall can push him. -/
  wall : Int
  /-- By so many movements, 3 at most, `$785` may keep the screen longer than 15: while he is hurt it stands still. -/
  wait : Nat := 0

/-! ## One movement -/

structure Spot where
  x : Int
  l : Int
  s : Int
  k : Nat
  owes : Nat
  quick : Bool
  warm : Bool

/-- His distance from the screen's edge. -/
def Spot.dist (a : Spot) : Int := a.x / 256 - a.l

/-- **His routine**: `t` is the speed before the screen's edge may stop him. -/
structure Go (a c : Spot) (t : Int) : Prop where
  screen : a.l ≤ c.l
  moves : c.l = a.l ∨ 73 ≤ c.dist
  kept : 2 ≤ a.k → c.l = a.l
  follow : a.k ≤ 1 → c.dist ≤ a.dist ∨ c.dist ≤ 116
  place : c.x ≤ a.x + 16 * max 0 (t / 256) ∨ c.x ≤ 256 * c.l + 255
  stop : c.s ≤ 255 → c.x ≤ a.x ∨ c.x ≤ 256 * c.l + 255 ∨ c.dist = 239
  speed : c.s = t ∨ 0 ≤ c.s ∧ c.s ≤ 255 ∧ c.owes ≤ 1
  owes : c.owes ≤ 2 ∧ (256 ≤ t → c.owes ≤ 1)
  top : t ≤ 10495
  rise : t ≤ max a.s 0 + 456
  rush : a.quick = true → t + 152 * c.owes ≤ 863 ∧ t + 40 * c.owes ≤ 751
  fast : a.quick = false → t + 152 * c.owes ≤ max a.s 0 + 152 * a.owes + 456 ∧ t + 40 * c.owes ≤ max a.s 0 + 40 * a.owes + 456
  slow : a.quick = false → a.s < 6400 → a.s < 0 ∧ t ≤ 455 ∧ c.owes ≤ 1 ∨
    t + 152 * c.owes ≤ max a.s 0 + 152 * a.owes + (if a.warm then 416 else 304) ∧ t + 40 * c.owes ≤ max a.s 0 + 40 * a.owes + 416
  down : -t ≤ max (-a.s) 0 + 456
  heat : c.warm = true → a.warm = true ∨ 7168 ≤ t ∨ t < -6912
  cool : c.warm = false → t < 7168
  quick : c.quick = true → a.quick = true ∨ 6400 ≤ t ∨ t < -6144
  timer : c.k ≤ a.k - 1

/-- **A push out of a wall**, by a pixel: to the right only if he does not run to the right. -/
structure Push (W : Int) (c b : Spot) : Prop where
  way : c.s ≤ 255 ∧ b.x = c.x + 256 ∨ b.x = c.x - 256
  screen : b.l = c.l
  speed : 0 ≤ b.s ∧ b.s ≤ 255
  timer : b.k ≤ 16
  owes : b.owes ≤ 2
  fine : b.warm = false → b.s + 152 * b.owes ≤ 456
  quick : b.quick = true → c.quick = true ∨ 6400 ≤ c.s ∨ c.s < -6144
  warm : b.warm = c.warm
  wall : b.x < 256 * (W + 1)

/-! ## Tables -/

/-- One movement more, from a speed that counts 456 - `w` for each `owes`. -/
def up (w l : Int) : Int := min (10951 - w) (if l < 6400 then l + w else l + 456)
def lift (z w : Int) : Nat → Int
  | 0 => z
  | j + 1 => up w (lift z w j)
def way (z w v : Int) : Nat → Int
  | 0 => 0
  | j + 1 => way z w v j + 16 * min v (lift z w (j + 1) / 256)

/-- What he has done since the last push, or since the start (`first`). `Hot`: `$703` was 0 at that push, but he has been fast since then. -/
inductive Kind
  | first | firstHot | cold | coldHot | hot
  deriving DecidableEq
namespace Kind
def all : List Kind := [first, firstHot, cold, coldHot, hot]
theorem mem_all (K : Kind) : K ∈ all := by cases K <;> decide
def z : Kind → Int | first | firstHot => 152 | cold | coldHot => 456 | hot => 335
def w : Kind → Int | hot => 416 | _ => 304
def v : Kind → Int | first | cold => 27 | _ => 40
/-- The least number of movements. -/
def lo : Kind → Nat | firstHot | coldHot => 16 | _ => 0
/-- From here on the table is at speed 28 or more. -/
def fast : Kind → Nat | firstHot => 23 | coldHot => 22 | _ => 0
def from_ : Kind → Int → Int | first | firstHot => fun _ => begin_ | cold | coldHot => worth coldT | hot => worth hotT
/-- The value behind a push after `n` movements. From 14 on he may be `quick`, and that counts as hot. -/
def to_ (K : Kind) (n : Nat) : Int → Int := if 14 ≤ n then worth hotT else match K with | first | cold => worth coldT | _ => worth hotT
def calm : Kind → Bool | first | cold => true | _ => false
def heated : Kind → Kind | first => firstHot | cold => coldHot | K => K
def next (K : Kind) (quick : Bool) : Kind := if quick then hot else match K with | first | cold => cold | _ => hot
def lift (K : Kind) : Nat → Int := Lag.lift K.z K.w
def way (K : Kind) : Nat → Int := Lag.way K.z K.w K.v
/-- The pixels by which the distance can grow while `$785` runs, 15 movements or `f` more. -/
def grow (K : Kind) (f j : Nat) : Int := (K.way (min j (15 + f)) + 255) / 256
/-- The greatest excess over 116, from `e`, by a way `p` with a growth `g`. -/
def _root_.Smb.Level.Play.Lag.reach (p g e : Int) : Int := min (max 0 (e + g)) (e + (p + 255) / 256)
/-- How much below the table he is while he is warm and the table is not yet fast. -/
def short (K : Kind) (j : Nat) : Int := 112 * ((K.fast - j : Nat) : Int)
end Kind

/-- Beyond this many movements the tables only go on by 640. -/
def last : Nat := 96
def span : List Int := (List.range 242).map fun (n : Nat) => (n : Int) - 116

/-- The three ways to a new push, `j` movements after the last, with way `p` and growth `g`: he is stopped or goes back and is pushed to the right in the next movement, he is pushed to the left, or he is stopped at
the screen's right edge and pushed to the right. A movement more of `$785` costs 240 beforehand. -/
def pushR (K : Kind) (f j : Nat) (p g e : Int) : Bool := p + K.to_ (j + 1) (reach p g e + 1) ≤ K.from_ e + 240 * f + 640 * j + 384
def pushL (K : Kind) (f j : Nat) (p g e : Int) : Bool := p + K.to_ j (reach p g e) ≤ K.from_ e + 240 * f + 640 * j
def pushE (K : Kind) (f j : Nat) (p g e : Int) : Bool := e + g < 123 || decide (p + 256 + K.to_ j 124 ≤ K.from_ e + 240 * f + 640 * j)
/-- A start is at an excess of -60 or less. -/
def fits (K : Kind) (e : Int) : Bool := decide (e ≤ -60) || (K != .first && K != .firstHot)
def rowOk (K : Kind) (f j : Nat) (p g : Int) : Bool := span.all fun e => !fits K e ||
  ((decide (j + 1 < K.lo) || pushR K f j p g e) && (decide (j < max 1 K.lo) || (pushL K f j p g e && pushE K f j p g e)))
def tableOk : Bool := (List.range 4).all fun f => Kind.all.all fun K => (List.range (last + 1)).all fun j => rowOk K f j (K.way j) (K.grow f j)
theorem table_ok : tableOk = true := by native_decide

end Smb.Level.Play.Lag
