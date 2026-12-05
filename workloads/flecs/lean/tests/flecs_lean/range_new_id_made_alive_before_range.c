/* Prediction: an id made alive while no range holds it is not known to a
 * range created later around it. The range's cur starts below the id, so
 * ecs_new reaches it and asserts "already in use" (entity_index.c 277-279),
 * though the range still has free ids.
 *
 * Documented: EntitiesComponents.md "Manual Ids" (make_alive may be used on
 * an id that is not in use) and "Ranges" (only an active range that runs out
 * of ids makes entity creation assert; entity_ranges.h 54-62).
 *
 * Control: the same program with the range created before make_alive. */
#include "flecs.h"
#include <stdio.h>

static int run(int range_first) {
    ecs_world_t *world = ecs_mini();

    const ecs_entity_range_t *a = ecs_entity_range_new(world, 5000, 6000);
    ecs_entity_range_set(world, a);

    const ecs_entity_range_t *b = NULL;
    if (range_first) b = ecs_entity_range_new(world, 9000, 10000);
    ecs_make_alive(world, 9001);            /* 9001 is not in use: allowed */
    if (!range_first) b = ecs_entity_range_new(world, 9000, 10000);

    ecs_entity_range_set(world, b);

    int failed = 0;
    for (int i = 0; i < 4; i ++) {
        ecs_entity_t e = ecs_new(world);    /* predicted: the 2nd asserts */
        if ((uint32_t)e == 9001) {
            printf("FAIL: ecs_new returned the alive entity 9001\n"); failed = 1;
        }
        if ((uint32_t)e < 9000 || (uint32_t)e > 10000) {
            printf("FAIL: ecs_new returned %u, outside [9000, 10000]\n", (uint32_t)e); failed = 1;
        }
    }
    if (!ecs_is_alive(world, 9001)) { printf("FAIL: 9001 is no longer alive\n"); failed = 1; }

    ecs_fini(world);
    return failed;
}

int main(void) {
    if (run(1)) { printf("control failed\n"); return 2; }
    printf("control ok\n");
    return run(0);
}
