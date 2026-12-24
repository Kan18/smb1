/-!
# `tools/sum/earlypipe2-hints.cfg`, as a string

Made by `tools/sum/embed.sh earlypipe2-hints Play PipeHints pipeHints`.
-/
namespace Smb.Level.Play

def pipeHints : String := "# Hints for earlypipe2.cfg, read after frame.cfg (and normal.cfg): `cat earlypipe2.cfg frame.cfg [normal.cfg] earlypipe2-hints.cfg`.
# earlypipe2.cfg allows the pipe-top tiles only where 1-1's enterable pipe has them: $10 in $649, $11 in $64A
# (row 7, buffer columns 25/26), and in neither copy of Block_Metatile ($3E8/$3E9).
# BlockObjMT_Updater ($BEF4) writes Block_Metatile back into the buffer; PlayerHeadCollision stores the bumped cell
# there ($BD0D, $BD41) when small Mario bumps a tile that is not solid. That the bumped cell is not a pipe top follows
# from the head probe ($E41B) having read the same cell and the solid test ($DF8F) having failed. These lines keep
# that link.
#   follow the two cells per box, and split a probe's read so that a pipe top is a case of its own
track 649 64a
#   the probe's column is computed per value ($E408, GetBlockBufferAddr per A) and its address is kept in bands to its
#   return: column $06 below $D9 / $D9 / $DA / above, row $02 below $70 / $70 / above. Boxes that address $649 or $64A
#   exactly stay apart from all others. (Exact keys, `splitcr`, passed part 1 but made the check slow: up to 462 classes.)
splita e408 e408
psplita 9be1
splitcb 6 e40b e431 d9 da db
splitab e41d e41e 10 12 23 24
guard e41f e431 3 10
guard e41f e431 3 11
#   boxes that know the cells stay apart from boxes that do not, from the probe to the store
splitcb 649 e41d e431 10 12
splitcb 64a e41d e431 10 12
splitcb 649 dcc4 dcf6 10 12
splitcb 64a dcc4 dcf6 10 12
#   the coin and solid tests see the exact tile; their call and return boxes (at the callee's addresses, in the
#   caller's instance) keep the bands too
psplita dfa1
psplita df8f
psplita dfb0
splitcb 649 df8f dfb8 10 12
splitcb 64a df8f dfb8 10 12
#   PlayerHeadCollision is followed in its caller, so that its entry does not join boxes that read other cells
inline bced
splitcb 649 bced bd44 10 12
splitcb 64a bced bd44 10 12
splitcb 649 8a6b 8a6b 10 12
splitcb 64a 8a6b 8a6b 10 12
splitcb 649 8642 8642 10 12
splitcb 64a 8642 8642 10 12
#   and the bumped cell's address ($06 column, $02 row) stays in those bands, so that boxes that read other cells do not join
#   into a box whose address could be a pipe top (DestroyBlockMetatile, $8A6B, returns at $8642)
splitcb 2 e41f e431 70 80
splitcb 6 dcc4 dcf6 d9 da db
splitcb 2 dcc4 dcf6 70 80
splitcb 6 df8f dfb8 d9 da db
splitcb 2 df8f dfb8 70 80
splitcb 6 bced bd0d d9 da db
splitcb 2 bced bd0d 70 80
splitcb 6 8a6b 8a6b d9 da db
splitcb 2 8a6b 8a6b 70 80
splitcb 6 8642 8642 d9 da db
splitcb 2 8642 8642 70 80
"

end Smb.Level.Play
