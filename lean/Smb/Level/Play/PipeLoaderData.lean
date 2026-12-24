/-!
# `tools/sum/earlypipe2-loader.cfg`, as a string

Made by `tools/sum/embed.sh earlypipe2-loader Play PipeLoader pipeLoaderHints`.
-/
namespace Smb.Level.Play

def pipeLoaderHints : String := "# Hints for the level loader's own check with earlypipe2.cfg: `cat earlypipe2.cfg early-loader.cfg earlypipe2-loader.cfg`.
# The loader copies MetatileBuffer ($6A1-$6AD) into the block buffer column $6A0 at $94D6-$9503 (store at $94F7). With
# $10/$11 allowed only in $649/$64A, the box at the store must know that MetatileBuffer row 7 holds a pipe top only
# when the column is 25 or 26.
track 6a1 6ad
# GetBlockBufferAddr per column, so that the store's address is exact (without this the run fails at $94F7)
psplita 9be1
# ProcessAreaData ($9508, called at $94D3 just before the copy) and DecodeAreaData ($9595, which reaches VerticalPipe's
# DrawPipe at $9925) write MetatileBuffer, but early-loader.cfg's later `reads 9508`/`reads 9595` lines (the last
# `reads` line for a pc wins) leave MetatileBuffer out of their entries. The return boxes then fell back to the global
# bound of $6A8, which holds every pipe top. Same lists with MetatileBuffer kept:
reads 9508 14 e7 e8 6a0-6ad 725 726 728 72a 72b 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340
reads 9595 8 14 e7 e8 6a0-6ad 725 726 728 72a 72c 72d 72e 72f 730 731 732 734 741 742 743 74e 75d 75f 760 340
"

end Smb.Level.Play
